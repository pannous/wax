from apart_change import change
change("beside",
 ("(by simpa [Site.naming, Site.with, named] using at_)", "(by simp only [Site.naming, Site.with, named, List.mem_append]; exact .inl at_)"),
 ("        simpa [Site.naming, this, Site.with] using at_)", "        simp only [Site.naming, this, Site.with, List.mem_append]; exact .inl at_)"))
