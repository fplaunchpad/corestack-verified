/* zlib supplies only the DEFLATE codec. The caller has checked the tile
   bounds, byte count and fixed output dimensions. No retained pointers. */
#include <caml/mlvalues.h>
#include <zlib.h>

CAMLprim value esg_inflate(value src, value dst)
{
  uLongf size = caml_string_length(dst);
  int status = uncompress(Bytes_val(dst), &size,
                          (const Bytef *)String_val(src), caml_string_length(src));
  return Val_bool(status == Z_OK && size == caml_string_length(dst));
}
