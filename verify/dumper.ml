let () =
let args =
Array.to_list Sys.argv |> List.tl
in
InductiveD.exec2 args
