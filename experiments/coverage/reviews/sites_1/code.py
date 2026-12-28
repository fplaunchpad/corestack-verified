def r(f,o,n,c=1): return (f,o,n,c)
CHANGES={
# run.ml and reading
'C1':[r('run','In_channel.with_open_bin file In_channel.input_all in','(let s = In_channel.with_open_bin file In_channel.input_all in String.sub s 0 (String.length s / 8 * 8)) in')],  # a part of a number at the end is cut off
'C2':[r('run','In_channel.with_open_bin file In_channel.input_all','In_channel.with_open_bin file (fun c -> match In_channel.really_input_string c (Int64.to_int (In_channel.length c)) with Some s -> s | None -> "")')],  # a pipe has no length
'C3':[r('run','(Fill.blank 45_002 0) (Fill.blank 65_538 0)','(Fill.blank 45_002 0) (Fill.blank 2 0)')],  # only slower
'C4':[r('run','let to_ = open_out_bin out in Buffer.output_buffer to_ b; close_out to_; print_endline "done"','let to_ = open_out_bin out in Buffer.output_buffer to_ b; print_endline "done"; close_out_noerr to_')],
'C5':[r('run','  Sys.Safe.set_signal Sys.sigpipe Sys.Signal_ignore;\n','')],
'C6':[r('run','try Sys.with_async_exns (fun () ->','try (fun f -> f ()) (fun () ->')],
'C7':[r('run','      let s = In_channel','      let to0 = open_out_gen [Open_wronly;Open_creat;Open_append] 0o666 out in close_out to0;\n      let s = In_channel'),],  # OUT is made even when reading fails
'C8':[r('run','add (Program.bytes_of f); go later','add (Program.bytes_of f); if later.Aspect_code.p < 2_000_000 then go later')],  # large maps are cut short
'C9':[r('run','(Buffer.output_buffer','(Buffer.output_buffer')] ,
# proved code
'C10':[r('pixel_code','else if 128 <= top && top < 192 then lowest\n  else at_of','else at_of')],
'C11':[r('quarter_code','x + 1 <= v - 1 && (s = 0','x + 1 <= v && (s = 0')],
'C12':[r('quarter_code','w <> -1 && w + 2 <= x','w + 2 <= x')],
'C13':[r('quarter_code','((b - a) * (x - 65_536 * j)) 65_536 + 32_768) 65_536','((b - a) * (x - 65_536 * j)) 65_536) 65_536')],  # another guess: slower only
'C14':[r('aspect_code','else if 5 * b <= 12 * a && 5 * a <= 12 * b','else if 5 * b <= 13 * a && 5 * a <= 13 * b')],
'C15':[r('class_code','let r = if Bigint.( < ) a.total b.total','let r = if Bigint.( <= ) a.total b.total')],
'C16':[r('class_code','let lo = if h.good then h.lo else -1_000_000 in let hi = if h.good then h.hi else 1_000_000 in','let lo = h.lo in let hi = h.hi in')],
'C17':[r('percent_code','let next = if t.q < c - 1 then t.q + 1 else t.q in','let next = t.q + 1 in')],
'C18':[r('question_code','1 <= v && v <= 1_000_000_000_000','0 <= v && v <= 1_000_000_000_000')],
'C19':[r('answer_code','else if count_of s < m || View.length s','else if View.length s')],
'C20':[r('aspect_code','(there_of s j (r + 1) c (p + w))','(there_of s j (r + 1) c (p + w - 1))')],
'C21':[r('order_code','(k - c) :: highs later c','k :: highs later c')],
}
CHANGES['C9']=[r('run','| _ -> say "sites IN OUT"; exit 1)','| [| _; file |] -> ignore file; exit 0\n    | _ -> say "sites IN OUT"; exit 1)')]
