{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ConeFactor where

-- The pullback in H⁹ need only hit five times the standard class.
-- This suffices for an exponent bound and avoids an orientation choice.
open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; abs)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; isConnectedPathSⁿ)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun; πₙSⁿ≅HⁿSⁿ)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupIso; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc; rUnitℤ·; Iso-pres-gen₁)
open import Cubical.ZCohomology.Base using (coHom)
open import Cubical.ZCohomology.GroupStructure using (coHomGr; coHomFun; coHomMorph)



module Read (n : ℕ) where
  X = S₊∙ (suc n)
  G = π'Gr n X
  H = coHomGr (suc n) (S₊ (suc n))
  E = πₙSⁿ≅HⁿSⁿ n
  read = GroupEquiv→GroupHom E
  v : fst G
  v = ST.∣ idfun∙ X ∣₂
  u : fst H
  u = fst read v

  abstract
    reflect : (x y : fst G) → fst read x ≡ fst read y → x ≡ y
    reflect x y p = sym (retEq (fst E) x) ∙ cong (invEq (fst E)) p ∙ retEq (fst E) y

    multiple : (a : fst H) → Σ[ k ∈ ℤ ] a ≡ k ℤ[ H ]· u
    multiple = Iso-pres-gen₁ G H v (πₙ'Sⁿ-gen-by-idfun n) (GroupEquiv→GroupIso E)

    -- Multiply the attaching class by the integer representing the lift.
    factor : (b : ℕ) (f : X →∙ X) (a : fst H) →
      coHomFun (suc n) (fst f) a ≡ pos b ℤ[ H ]· u →
      Σ[ k ∈ ℤ ] pos b ℤ[ G ]· v ≡ k ℤ[ G ]· ST.∣ f ∣₂
    factor b f a p = let k = fst (multiple a) in
      k , reflect (pos b ℤ[ G ]· v) (k ℤ[ G ]· ST.∣ f ∣₂) (homPresℤ· read v (pos b)
        ∙ sym p ∙ cong (coHomFun (suc n) (fst f)) (snd (multiple a))
        ∙ homPresℤ· (coHomMorph (suc n) (fst f)) u k
        ∙ sym (homPresℤ· read ST.∣ f ∣₂ k))


