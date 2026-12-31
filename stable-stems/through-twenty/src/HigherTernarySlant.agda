{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherTernarySlant where

-- The external product with a sphere generator detects nondivisibility
-- in any positive degree. Peel off the meridians, then use exactness.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (∙∙lCancel)
open import Cubical.Foundations.Path using (compPathr-cancel; Square→compPath)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_)
open import Cubical.HITs.Sn using (S₊; ptSn)
open import Cubical.HITs.S1 using (S¹; loop; base)
open import Cubical.HITs.Susp using (Susp; north; south; merid)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (0ₖ)
open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1; Kn→ΩKn+10ₖ)
open import Cubical.ZCohomology.RingStructure.CupProduct
open import StemSeven.LoopCoefficient using (null-loop)
open import Cubical.ZCohomology.RingStructure.RingLaws using (0ₖ-⌣ₖ)
import Cubical.HITs.SetTruncation as S
open import TernaryCoefficientTower using (Coeff; module Coeff; module Lower)
open import StemSeven.CubeKernel using (Exact)
open import StemSeven.CubeSuspension using (Div)
open import HigherTernaryKernel using (module Step)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim

private
  abstract
    common : {X Y : Type₀} (f : Susp X → Y) (b : Y) → ((s : Susp X) → f s ≡ b) →
      (x y : X) → cong f (merid x) ≡ cong f (merid y)
    common f b h x y = sym (compPathr-cancel (sym (h south)) _)
      ∙ cong (_∙ sym (h south)) (p x ∙ sym (p y)) ∙ compPathr-cancel (sym (h south)) _
      where
      p : (z : _) → cong f (merid z) ∙ h south ≡ h north ∙ refl
      p z = Square→compPath {p = cong f (merid z)} {q = refl} {r = h north} {s = h south}
        (λ i → h (merid z i))

atom : (n : ℕ) → S₊ (suc n) → coHomK (suc n)
atom n = Tr.∣_∣ₕ

module On (k : ℕ) {A : Type₀} (d : Dim.Dimension ℓ-zero (suc k) A)
   (v : A → coHomK (suc k)) where
  abstract
    read : (n : ℕ) {Y : Pointed₀} (a : Coeff (suc (n + k)) Y) →
      Exact (2 + (n + k)) Y (Coeff.op a) →
      ((x : S₊ (suc n)) (z : A) → fst (Coeff.op a) (atom n x ⌣ₖ v z) ≡ pt Y) →
      Div (suc k) S.∣ v ∣₂
    read zero {Y} a ex p = Step.descend a ex A d v λ z → B.D.loop (v z)
      ∙ cong (λ q → sym (snd f) ∙∙ q ∙∙ snd f)
        (null-loop (λ x → fst f (atom 0 x ⌣ₖ v z)) (pt Y) (λ x → p x z) base loop)
      ∙ ∙∙lCancel (snd f)
      where
      f : coHomK-ptd (2 + k) →∙ Y
      f = Coeff.op a
      module B = Lower a
    read (suc n) {Y} a ex p = read n B.next (Step.descend a ex)
      λ x z → B.D.loop (atom n x ⌣ₖ v z)
        ∙ cong (λ q → sym (snd f) ∙∙ q ∙∙ snd f) (common
          (λ s → fst f (atom (suc n) s ⌣ₖ v z)) (pt Y) (λ s → p s z) x (ptSn (suc n)))
        ∙ sym (B.D.loop (atom n (ptSn (suc n)) ⌣ₖ v z))
        ∙ cong (fst B.D.op) (0ₖ-⌣ₖ (suc n) (suc k) (v z)) ∙ snd B.D.op
      where
      f : coHomK-ptd (3 + (n + k)) →∙ Y
      f = Coeff.op a
      module B = Lower a

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat as N using (snotz; injSuc)
open import Cubical.Data.Int using (ℤ; pos; abs; abs·) renaming (_+_ to _+ℤ_)
open import Cubical.Data.Empty using (⊥; isProp⊥)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.ZCohomology.GroupStructure using (_+ₖ_; _+ₕ_)
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ; HⁿSⁿ-gen)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)

module Double (k : ℕ) where
  private
    twice : S₊ (suc k) → coHomK (suc k)
    twice y = atom k y +ₖ atom k y
    module A = On k (Dim.sphere (suc k)) twice using (read)
    ev = Iso.fun (fst (Hⁿ-Sⁿ≅ℤ k))
    add = IsGroupHom.pres· (snd (Hⁿ-Sⁿ≅ℤ k))
    q : coHom (suc k) (S₊ (suc k))
    q = S.∣ atom k ∣₂
    small : (n : ℕ) → n N.· 3 ≡ 2 → ⊥
    small zero p = snotz (sym p)
    small (suc n) p = snotz (injSuc (injSuc p))
    impossible : (z : ℤ) → z +ℤ (z +ℤ z) ≡ pos 2 → ⊥
    impossible z p = small (abs z) (N.·-comm (abs z) 3 ∙ sym (abs· (pos 3) z) ∙ cong abs p)

  abstract
    nonzero : (n : ℕ) {Y : Pointed₀} (a : Coeff (suc (n + k)) Y) →
      Exact (2 + (n + k)) Y (Coeff.op a) →
      ((x : S₊ (suc n)) (y : S₊ (suc k)) → fst (Coeff.op a) (atom n x ⌣ₖ twice y) ≡ pt Y) → ⊥
    nonzero n a ex h = T.rec isProp⊥ (λ { (v , t) → impossible (ev v)
      (sym (add v (v +ₕ v) ∙ cong (ev v +ℤ_) (add v v)) ∙ cong ev t
        ∙ add q q ∙ cong₂ _+ℤ_ (HⁿSⁿ-gen k) (HⁿSⁿ-gen k)) }) (A.read n a ex h)
