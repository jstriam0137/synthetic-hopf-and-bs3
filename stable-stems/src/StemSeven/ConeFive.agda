{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ConeFive where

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
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.MooreTop using (D; unit; top)

open import StemSeven.ConeFactor using (module Read)

Pull : ℕ → (S₊ 9 → S₊ 9) → Type₀
Pull m v = T.∥ Σ[ a ∈ coHom 9 (S₊ 9) ] coHomFun 9 v a ≡ pos m ℤ[ coHomGr 9 (S₊ 9) ]· ST.∣ Tr.∣_∣ₕ ∣₂ ∥₁

Lift : (S₊ 9 → S₊ 9) → Type₀
Lift = Pull 5

private
  signed : (A : Group₀) (d : ℤ) → Exponent (abs d) A →
    (x : fst A) → d ℤ[ A ]· x ≡ GroupStr.1g (snd A)
  signed A (pos n) p x = p x
  signed A (negsuc n) p x = ℤ·-negsuc A n x
    ∙ cong (GroupStr.inv (snd A)) (p x) ∙ GroupTheory.inv1g A

  control : (b : ℕ) (f : S₊∙ 9 →∙ S₊∙ 9) (k : ℤ) →
    pos b ℤ[ D ]· unit ≡ k ℤ[ D ]· ST.∣ f ∣₂ →
    (d : ℤ) → ST.∣ f ∣₂ ≡ d ℤ[ D ]· unit →
    Exponent b (π'Gr 8 (P.cofib∙ (fst f)))
  control b f k eq d e = ST.elim (λ _ → ST.isSetPathImplicit) at
    where
    A = π'Gr 8 (P.cofib∙ (fst f))


    bound = signed A d (top f (abs d) (d , refl , e))

    at : (g : S₊∙ 9 →∙ P.cofib∙ (fst f)) →
      pos b ℤ[ A ]· ST.∣ g ∣₂ ≡ GroupStr.1g (snd A)
    at g = cong (pos b ℤ[ A ]·_) (sym (cong ST.∣_∣₂ (∘∙-idˡ g)))
      ∙ sym (homPresℤ· send unit (pos b))
      ∙ cong (fst send) (eq ∙ cong (k ℤ[ D ]·_) e)
      ∙ homPresℤ· send (d ℤ[ D ]· unit) k
      ∙ cong (k ℤ[ A ]·_) (homPresℤ· send unit d ∙ bound (fst send unit))
      ∙ rUnitℤ· A k
      where
      send = π'∘∙Hom 8 g

  bound : (b : ℕ) (v : S₊ 9 → S₊ 9) → Pull b v → Exponent b (π'Gr 8 (P.cofib∙ v))
  bound m v witness x = Tr.rec {n = 1} (ST.squash₂ _ _) (λ b →
    T.rec (ST.squash₂ _ _) (λ { (a , p) →
      let f = v , b
          k = Read.factor 8 m f a p
          d = πₙ'Sⁿ-gen-by-idfun 8 ST.∣ f ∣₂
      in control m f (fst k) (snd k) (fst d) (snd d) x }) witness)
    (fst (isConnectedSubtr 1 8 (isConnectedPathSⁿ 8 (v (ptSn 9)) (ptSn 9))))

abstract
  five : (v : S₊ 9 → S₊ 9) → Lift v → Exponent 5 (π'Gr 8 (P.cofib∙ v))
  five = bound 5
