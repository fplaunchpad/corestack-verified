let () =
  match Array.to_list Sys.argv with
  | [_;"india";dir;boundaries;shape;out;kernel] -> India.run ~shape dir boundaries out kernel
  | [_;"india";dir;boundaries;out;kernel] -> India.run dir boundaries out kernel
  | [_;"replay";file;out;kernel] -> Replay.run file out kernel
  | [_;dir;out;kernel;tile] -> Pipeline.process dir out kernel (int_of_string tile)
  | _ -> failwith "expected INPUT NEW_OUTPUT_DIRECTORY LEAN_EXECUTABLE TILE_SIZE"
