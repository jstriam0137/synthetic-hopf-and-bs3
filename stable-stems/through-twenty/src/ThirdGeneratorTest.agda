{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdGeneratorTest where

-- For a chart of a cyclic group of order 24, killing the marked
-- degree-one element suffices.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)

module At {G H : Group₀} (e : GroupEquiv (ℤGroup/ 24) G) (f : GroupHom G H) where
  private module A = Chart 23 G e
  abstract
    kills : isInKer f (fst (fst e) (1 , tt)) → (x : fst G) → isInKer f x
    kills q x =
      let n = pos (fst (invEq (fst e) x)) in
      cong (fst f) (sym (A.generates x)) ∙ homPresℤ· f A.generator n
      ∙ cong (n ℤ[ H ]·_) q ∙ rUnitℤ· H n
