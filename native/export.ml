(* Local interoperability adapters for a single annual worksheet and vector layer.
   The ZIP container and the SQLite pager are delegated to system utilities. *)
open Printf
type value = Text of string | Number of float
type row = (string * value) list
let write path data=Out_channel.with_open_bin path (fun out->output_string out data)
let run exe args =
  let pid=Unix.create_process exe (Array.of_list(exe::args)) Unix.stdin Unix.stdout Unix.stderr in
  if snd(Unix.waitpid [] pid)<>Unix.WEXITED 0 then failwith (exe^" failed")
let abs p=if Filename.is_relative p then Filename.concat (Sys.getcwd()) p else p
let temp f =
  let p=Filename.temp_file "crop" ".tmp" in
  Fun.protect ~finally:(fun ()->if Sys.file_exists p then Sys.remove p) (fun ()->f p)
let number f=if not(Float.is_finite f) then invalid_arg "nonfinite export" else sprintf "%.17g" f
let xml s =
  let b=Buffer.create 24 in
  String.iter (function '&'->Buffer.add_string b "&amp;" | '<'->Buffer.add_string b "&lt;"
    | '>'->Buffer.add_string b "&gt;" | '"'->Buffer.add_string b "&quot;"
    | c when Char.code c < 32 -> invalid_arg "control character"
    | c->Buffer.add_char b c) s; Buffer.contents b
let rec col i = (if i<26 then "" else col (i/26-1)) ^ String.make 1 (Char.chr (65+i mod 26))
let check_rows (rows:row list) =
  let fields=List.map fst (List.hd rows) in
  if not(List.for_all (fun r->List.map fst r=fields) rows) then invalid_arg "mismatched schema";
  fields
let workbook path rows =
  let fields=check_rows rows in
  let path=abs path in
  if Sys.file_exists path then failwith ("output exists: "^path);
  let base=Filename.temp_dir "crop" "xlsx" in
  let prev=Sys.getcwd() in
  let files=ref [] and dirs=["_rels";"xl";"xl/_rels";"xl/worksheets"] in
  Fun.protect ~finally:(fun () ->
    Sys.chdir prev;
    List.iter (fun f->Sys.remove (Filename.concat base f)) !files;
    List.iter (fun d->let p=Filename.concat base d in if Sys.file_exists p then Unix.rmdir p) (List.rev dirs);
    Unix.rmdir base)
    (fun () ->
     Sys.chdir base;List.iter (fun d->Unix.mkdir d 0o700) dirs;
     let put name data=write name data; files:=name::!files in
     put "[Content_Types].xml" {|<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types"><Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/><Default Extension="xml" ContentType="application/xml"/><Override PartName="/xl/workbook.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet.main+xml"/><Override PartName="/xl/worksheets/sheet1.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.worksheet+xml"/></Types>|};
     let rel kind target=sprintf {|<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships"><Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/%s" Target="%s"/></Relationships>|} kind target in
     put "_rels/.rels" (rel "officeDocument" "xl/workbook.xml");
     put "xl/_rels/workbook.xml.rels" (rel "worksheet" "worksheets/sheet1.xml");
     put "xl/workbook.xml" {|<workbook xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main" xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships"><sheets><sheet name="croppingIntensity_annual" sheetId="1" r:id="rId1"/></sheets></workbook>|};
     let b=Buffer.create 1000 in
     let add f=bprintf b f in
     add {|<worksheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main"><sheetData>|};
     List.iteri (fun j row ->
       add {|<row r="%d">|} (j+1);
       List.iteri (fun i (_,c) ->
         add {|<c r="%s%d" |} (col i) (j+1);
         match c with
         | Text s->add {|t="inlineStr"><is><t>%s</t></is></c>|} (xml s)
         | Number f->add {|t="n"><v>%s</v></c>|} (number f)) row;
       add "</row>") (List.map (fun h -> h,Text h) fields::rows);
     add "</sheetData></worksheet>";
     put "xl/worksheets/sheet1.xml" (Buffer.contents b);
     run "zip" (["-q";"-X";path] @ !files))
let sql_quote s =
  if String.contains s '\000' then invalid_arg "NUL";
  "'"^String.concat "''" (String.split_on_char '\'' s)^"'"
let wkb epsg (g:Geo.region) =
  let b=Buffer.create 128 in
  let i x=Buffer.add_int32_le b (Int32.of_int x) in
  let header x=Buffer.add_char b '\001';i x in
  let polygon p=header 3; i(Array.length p);
    Array.iter (fun ring->i(Array.length ring);
      Array.iter (fun point->Array.iter (fun v->Buffer.add_int64_le b (Int64.bits_of_float v)) point) ring) p in
  Buffer.add_string b "GP\000\001";i epsg;
  if Array.length g.polygons=1 then polygon g.polygons.(0)
  else (header 6;i(Array.length g.polygons);Array.iter polygon g.polygons);
  let hex=Buffer.create 256 in String.iter (fun c->bprintf hex "%02x" (Char.code c)) (Buffer.contents b);
  "X'"^Buffer.contents hex^"'"
let gpkg ?(epsg=32643) path elements =
  if Sys.file_exists path then failwith ("output exists: "^path);
  let fields=check_rows (List.map snd elements) in
  let wkt=String.trim(In_channel.with_open_text "32643.wkt" In_channel.input_all) in
  let b=Buffer.create 1000 in
  let add f=bprintf b f in
  add {|PRAGMA application_id=0x47504b47;
PRAGMA user_version=10300;
BEGIN;
CREATE TABLE gpkg_spatial_ref_sys(srs_name TEXT NOT NULL,srs_id INTEGER PRIMARY KEY,organization TEXT NOT NULL,organization_coordsys_id INTEGER NOT NULL,definition TEXT NOT NULL,description TEXT);
INSERT INTO gpkg_spatial_ref_sys VALUES ('Undefined Cartesian',-1,'NONE',-1,'undefined',NULL),('Undefined geographic',0,'NONE',0,'undefined',NULL),('WGS 84',4326,'EPSG',4326,'GEOGCS["WGS 84",DATUM["WGS_1984",SPHEROID["WGS 84",6378137,298.257223563]],PRIMEM["Greenwich",0],UNIT["degree",0.0174532925199433]]',NULL),('WGS 84 / UTM zone 43N',32643,'EPSG',32643,%s,NULL);
CREATE TABLE gpkg_contents(table_name TEXT PRIMARY KEY,data_type TEXT NOT NULL,identifier TEXT UNIQUE,description TEXT DEFAULT '',last_change DATETIME NOT NULL DEFAULT (strftime('%%Y-%%m-%%dT%%H:%%M:%%fZ','now')),min_x DOUBLE,min_y DOUBLE,max_x DOUBLE,max_y DOUBLE,srs_id INTEGER REFERENCES gpkg_spatial_ref_sys);
CREATE TABLE gpkg_geometry_columns(table_name TEXT NOT NULL UNIQUE REFERENCES gpkg_contents,column_name TEXT NOT NULL,geometry_type_name TEXT NOT NULL,srs_id INTEGER NOT NULL REFERENCES gpkg_spatial_ref_sys,z TINYINT NOT NULL,m TINYINT NOT NULL,PRIMARY KEY(table_name,column_name));
INSERT INTO gpkg_contents(table_name,data_type,identifier,srs_id) VALUES ('intensity','features','intensity',%d);
INSERT INTO gpkg_geometry_columns VALUES ('intensity','geom','GEOMETRY',%d,0,0);
CREATE TABLE intensity(fid INTEGER PRIMARY KEY AUTOINCREMENT,geom GEOMETRY|} (sql_quote wkt) epsg epsg;
  List.iter (fun k->add ",%s %s" (sql_quote k) (if k="uid" then "TEXT" else "REAL")) fields;
  add ");\n";
  List.iter (fun (g,row)->add "INSERT INTO intensity VALUES(NULL,%s" (wkb epsg g);
    List.iter (fun (_,v)->add ",%s" (match v with Text s->sql_quote s|Number f->number f)) row;
    add ");\n") elements;
  add "COMMIT;\n";
  temp (fun p->write p (Buffer.contents b);
    let fd=Unix.openfile p [Unix.O_RDONLY] 0 in
    let pid=Unix.create_process "sqlite3" [|"sqlite3";"-batch";"-bail";abs path|] fd Unix.stdout Unix.stderr in
    Unix.close fd;
    if snd(Unix.waitpid [] pid)<>Unix.WEXITED 0 then failwith "sqlite3 failed")
