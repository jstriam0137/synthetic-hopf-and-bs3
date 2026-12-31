{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicDetermination where

-- Compare two homomorphisms out of a cyclic group by evaluating
-- on one specified generator. Only the source needs a chart.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom; isInKer)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.TwoValues using (module Cyclic)

module At (d : ℕ) {G : Group₀} (e : GroupEquiv (ℤGroup/ (2 + d)) G)
  (a : fst G) (mark : fst (fst e) (1 , tt) ≡ a) where
  private module C = Cyclic d e a mark
  abstract
    evaluate : {H : Group₀} (f : GroupHom G H) (x : fst G) →
      fst f x ≡ pos (C.coefficient x) ℤ[ H ]· fst f a
    evaluate f x = cong (fst f) (C.expand x) ∙ homPresℤ· f a (pos (C.coefficient x))

    agree : {H : Group₀} (f g : GroupHom G H) → fst f a ≡ fst g a →
      (x : fst G) → fst f x ≡ fst g x
    agree {H} f g p x = evaluate f x ∙ cong (pos (C.coefficient x) ℤ[ H ]·_) p
      ∙ sym (evaluate g x)

    zero : {H : Group₀} (f : GroupHom G H) → isInKer f a → (x : fst G) → isInKer f x
    zero {H} f p x = evaluate f x ∙ cong (pos (C.coefficient x) ℤ[ H ]·_) p
      ∙ rUnitℤ· H (pos (C.coefficient x))
