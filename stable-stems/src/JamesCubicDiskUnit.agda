{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module JamesCubicDiskUnit where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Int using (ℤ; pos; abs; abs·; _·_)
open import Cubical.Data.Nat using (ℕ; zero; suc; snotz; injSuc; 0≡m·0)
import Cubical.Data.Nat as Nat
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Sn.Multiplication using (SphereSmashIso)
open import Cubical.HITs.Susp using (congSuspIso; suspFun)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.James.Base as W
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·ℤ)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ)
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
import ThirdJamesBoundary as B
import JamesTopSmash as S
import JamesCubicTopDisk as Disk
import JamesThreeLetterProduct as T
import TripleSmashCupDegree as Triple
import SmashTwoSuspensions as Double
open import JamesLowDimension using (dim-stage₂)
import Cubical.HITs.James.Inductive.Base as I

γ : B.Stage.𝕁 3 → coHomK 6
γ = T.cubic ∘ T.as-words

private
  u : S₊ 2 → coHomK 2
  u = Tr.∣_∣ₕ
  oneQ : (z : S₊ 2) → T.quadratic (z W.∷ W.[]) ≡ 0ₖ 4
  oneQ z = rUnitₖ 4 _ ∙ ⌣ₖ-0ₖ 2 2 (u z)
  twoQ : (y z : S₊ 2) → T.quadratic (y W.∷ z W.∷ W.[]) ≡ u y ⌣ₖ u z
  twoQ y z = cong₂ _+ₖ_ (cong (u y ⌣ₖ_) (rUnitₖ 2 _)) (oneQ z) ∙ rUnitₖ 4 _
  oneC : (z : S₊ 2) → T.cubic (z W.∷ W.[]) ≡ 0ₖ 6
  oneC z = rUnitₖ 6 _ ∙ ⌣ₖ-0ₖ 2 4 (u z)
  twoC : (y z : S₊ 2) → T.cubic (y W.∷ z W.∷ W.[]) ≡ 0ₖ 6
  twoC y z = cong₂ _+ₖ_ (cong (u y ⌣ₖ_) (oneQ z) ∙ ⌣ₖ-0ₖ 2 4 _) (oneC z) ∙ rUnitₖ 6 _
  threeC : (x y z : S₊ 2) → γ (T.finite-word (x , y , z)) ≡ u x ⌣ₖ (u y ⌣ₖ u z)
  threeC x y z = cong T.cubic (T.three-letters-agree (x , y , z)) ∙
    cong₂ _+ₖ_ (cong (u x ⌣ₖ_) (twoQ y z)) (twoC y z) ∙ rUnitₖ 6 _

  chart : Iso (typ S.Triple) (S₊ 6)
  chart = compIso (Double.For.two S.Double) (congSuspIso (congSuspIso (SphereSmashIso 2 2)))

  factor : (m n : ℕ) → m Nat.· n ≡ 1 → n ≡ 1
  factor zero _ p = Empty.rec (snotz (sym p))
  factor (suc m) zero p = Empty.rec (snotz (sym p ∙ sym (0≡m·0 (suc m))))
  factor (suc m) (suc zero) _ = refl
  factor (suc m) (suc (suc n)) p = Empty.rec (snotz (injSuc p))

  integral-unit : (h : GroupHom ℤGroup ℤGroup) (z : ℤ) →
    fst h z ≡ pos 1 → abs z ≡ 1
  integral-unit h z hit = factor (abs (fst h (pos 1))) (abs z) (Nat.·-comm _ _
    ∙ sym (abs· z (fst h (pos 1))) ∙ cong abs
      (ℤ·≡· z (fst h (pos 1)) ∙ sym (homPresℤ· h (pos 1) z) ∙ cong (fst h) (rUnitℤ·ℤ z) ∙ hit))

  degree = Hⁿ-Sⁿ≅ℤ 5

-- The integral value is evaluated on the literal relative three-disk.
disk-value : (typ Disk.Q → coHomK 6) → ℤ
disk-value f = Iso.fun (fst degree) ST.∣ f ∘ Disk.top ∣₂

disk-unit : (f : typ Disk.Q → coHomK 6) →
  ((w : B.Stage.𝕁 3) → f (S.cell 2 w) ≡ γ w) → abs (disk-value f) ≡ 1
disk-unit f on-word = PT.rec (Nat.isSetℕ _ _) choose (Disk.top-covers-six (fst S.triple ∘ Iso.inv chart))
  where
  choose : Σ[ a ∈ (S₊ 5 → S₊ 5) ] (Disk.top ∘ suspFun a ≡ fst S.triple ∘ Iso.inv chart) →
    abs (disk-value f) ≡ 1
  choose (a , agreed) = integral-unit test (disk-value f)
    (cong (fst pair) (Iso.ret (fst degree) ST.∣ f ∘ Disk.top ∣₂)
    ∙ cong (fst Triple.functional) (cong ST.∣_∣₂ (funExt λ w → cong f
      (cong (λ g → g (Iso.fun chart w)) agreed ∙ cong (fst S.triple) (Iso.ret chart w))))
    ∙ Triple.triple-evaluates-one (f ∘ fst S.triple)
      (λ x y z → on-word (T.finite-word (x , y , z)) ∙ threeC x y z))
    where
    pair = compGroupHom (coHomMorph 6 (suspFun a ∘ Iso.fun chart)) Triple.functional
    test = compGroupHom (GroupIso→GroupHom (invGroupIso degree)) pair

descended-cubic : PT.∥ Σ[ f ∈ (typ Disk.Q → coHomK 6) ]
  ((w : B.Stage.𝕁 3) → f (S.cell 2 w) ≡ γ w) ∥₁
descended-cubic = PT.map extend (dim-stage₂ (λ w → 0ₖ 6 ≡ γ (I.incl w)) (λ w →
  isConnectedSubtr 5 1 (isConnectedPath 6 (isConnectedKn 5) _ _)))
  where
  extend : ((w : B.Stage.𝕁 2) → 0ₖ 6 ≡ γ (I.incl w)) →
    Σ[ f ∈ (typ Disk.Q → coHomK 6) ] ((w : _) → f (S.cell 2 w) ≡ γ w)
  extend null = f , λ _ → refl
    where
    f : typ Disk.Q → coHomK 6
    f (P.inl _) = 0ₖ 6
    f (P.inr w) = γ w
    f (P.push w i) = null w i
