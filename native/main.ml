let () =
  match Array.to_list Sys.argv with
  | [_;"replay";file;out;kernel] -> Replay.run file out kernel
  | [_;dir;out;kernel;tile] -> Pipeline.process dir out kernel (int_of_string tile)
  | _ -> failwith "expected INPUT NEW_OUTPUT_DIRECTORY LEAN_EXECUTABLE TILE_SIZE"
