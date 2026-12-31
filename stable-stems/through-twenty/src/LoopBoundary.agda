{-# OPTIONS --safe --cubical --guardedness #-}
module LoopBoundary where

-- A boundary followed by suspension is zero for each fibre comparison.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed

open import Cubical.Foundations.Equiv using (isEquiv; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
import Cubical.HITs.PropositionalTruncation as T

open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.LES using (module π'LES)

open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom; IsGroupHom; isInKer)
import Cubical.HITs.Susp
import LoopHopf

module Along {X Y : Pointed₀} (h : LoopHopf.Between.James X Y) (j : X →∙ π'LES.fib h)
    (triangle : (x : typ X) → fst (fst j x) ≡ fst (LoopHopf.Between.σ X Y) x)
    (n : ℕ) (e : isEquiv (fst (π'∘∙Hom n j))) where
  private
    module L = LoopHopf.Between X Y
    open L.With h j triangle n
    open L.Degree h j triangle n e using (boundary)
    chart : GroupEquiv (π'Gr n X) (π'Gr n F.fib)
    chart = (fst include , e) , snd include

  abstract
    killed : (x : π' (suc (suc (suc n))) (Cubical.HITs.Susp.Susp∙ (typ Y))) →
      isInKer E (fst boundary x)
    killed x = square (fst boundary x) ∙ cong (Iso.fun adj)
      (cong (fst project) (secEq (fst chart) (fst (F.B→fib n) (fst (L.Target.down (suc n)) x)))
        ∙ F.Im-B→fib⊂Ker-fib→A n _ T.∣ fst (L.Target.down (suc n)) x , refl ∣₁)
      ∙ IsGroupHom.pres1 (snd (L.Source.up n))
