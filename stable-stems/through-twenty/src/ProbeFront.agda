{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFront where

-- Apply the four-slot action to paths decoded from the full match.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as T
open IsGroupHom
open import Cubical.Homotopy.Loopspace using (Ω)
open import MarkedProbeRows using (b)
open import MarkedHighNull using (B)
import MarkedSecondLayer as Layer
import EMLoopEntry
import ProbeMatchDecode as D

open import ProbeFrontCore public using (L; Vector; Tuple; front; over; Track; high; module At-point)
import ProbeFrontCore as C
origin : typ B → Tuple
origin y = fst (b 3) y , fst (b 4) y , fst (b 5) y , fst (b 6) y
module To-line (l : B →∙ Ω Layer.H) where
  module A = D.At-line l using (Match; module From; module Pair)
  open A using (Match)
  end : typ B → Tuple
  end y =
    EMLoopEntry.Slot.down 49 (D.slot3 l y) ,
    EMLoopEntry.Slot.down 50 (D.slot4 l y) ,
    EMLoopEntry.Slot.down 51 (D.slot5 l y) ,
    EMLoopEntry.Slot.down 57 (D.slot6 l y)
  paths : (p : Match) (y : typ B) → Track (origin y) (end y)
  paths p y = A.From.track3 p y , A.From.track4 p y , A.From.track5 p y , A.From.track6 p y
  module At-input (s : typ L) (y : typ B) where
    Target = over s (end y)
    Accept = Track (front s) (origin y)
    module V = C.At-input s (origin y) (end y) using (Δ; module With)
    delta : Match → Match → Vector
    delta p q = V.Δ (paths p y) (paths q y)
    module With (h : Accept) where
      route : Match → s ≡ Target
      route p = V.With.route h (paths p y)
      abstract
        apply : (p q : Match) (v : Vector) → delta p q ≡ v →
          At-point.shift s v ∙ route q ≡ route p
        apply p q = V.With.apply h (paths p y) (paths q y)
