{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesDiskUnit where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Sn.Multiplication using (SphereSmashIso)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct

private
  module JamesSmashDegree where
    open import Cubical.Foundations.Pointed.Homogeneous
    open import Cubical.Foundations.Equiv
    open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.HITs.S1 using (S¹; base; loop)
    open import Cubical.HITs.Susp using (north; south; merid)
    open import Cubical.HITs.SmashProduct using (_⋀∙_; SmashAdjIso; ⋀→Homogeneous≡)
    open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1; isHomogeneousKn)
    open import Cubical.ZCohomology.Groups.SphereProduct
    import StemSeven.JamesCross as Cross
    open import Cubical.Algebra.Group.Base

    S = S₊∙ 4
    Pair = S ⋀∙ S
    Triple = S ⋀∙ Pair
    unit : S →∙ coHomK-ptd 4
    unit = Tr.∣_∣ₕ , refl
    private
      pair-cup : S →∙ (S →∙ coHomK-ptd 8 ∙)
      fst pair-cup x = fst (⌣ₖ∙∙ 4 4) (fst unit x) ∘∙ unit
      snd pair-cup = →∙Homogeneous≡ (isHomogeneousKn 8) refl
      inner : Pair →∙ coHomK-ptd 8
      inner = Iso.inv SmashAdjIso pair-cup
      inner-letters : (y z : typ S) → fst inner (P.inr (y , z)) ≡ fst unit y ⌣ₖ fst unit z
      inner-letters y z = cong (λ f → fst (fst f y) z) (Iso.sec SmashAdjIso pair-cup)

      coord = isoToEquiv (SphereSmashIso 4 4)
      restrict : S₊ 4 × S₊ 8 → typ Triple
      restrict (x , t) = P.inr (x , invEq coord t)
      compare : S₊ 4 × S₊ 4 → S₊ 8
      compare p = fst coord (P.inr p)

      leftmost = compGroupIso (Hⁿ-Sⁿ≅Hⁿ-S¹×Sⁿ 7)
        (compGroupIso (×leftSuspensionIso 0 7) (compGroupIso (×leftSuspensionIso 1 7) (×leftSuspensionIso 2 7)))
      desuspend-product = GroupIso→GroupHom (invGroupIso leftmost)
      binary = GroupIso→GroupHom Cross.productIso

      hat : S₊ 8 → coHomK 8
      hat = fst inner ∘ invEq coord
      lift-path : fst (GroupIso→GroupHom leftmost) ST.∣ hat ∣₂ ≡
        ST.∣ (λ p → fst unit (fst p) ⌣ₖ hat (snd p)) ∣₂
      lift-path = cong ST.∣_∣₂ (funExt λ { (x , y) → four x y })
        where
        one : (a : S₊ 1) (y : S₊ 8) → Hⁿ-S¹×Sⁿ→Hⁿ-Sⁿ 7 hat a y
          ≡ _⌣ₖ_ {n = 1} {m = 8} Tr.∣ a ∣ₕ (hat y)
        one base y = refl
        one (loop i) y = refl

        two : (a : S₊ 2) (y : S₊ 8) →
          ↑Sⁿ×Sᵐ→Kₙ₊ₘ 0 7 (Hⁿ-S¹×Sⁿ→Hⁿ-Sⁿ 7 hat) a y
          ≡ _⌣ₖ_ {n = 2} {m = 8} Tr.∣ a ∣ₕ (hat y)
        two north y = refl
        two south y = refl
        two (merid a i) y j = Kn→ΩKn+1 9 (one a y j) i

        three : (a : S₊ 3) (y : S₊ 8) →
          ↑Sⁿ×Sᵐ→Kₙ₊ₘ 1 7 (↑Sⁿ×Sᵐ→Kₙ₊ₘ 0 7 (Hⁿ-S¹×Sⁿ→Hⁿ-Sⁿ 7 hat)) a y
          ≡ _⌣ₖ_ {n = 3} {m = 8} Tr.∣ a ∣ₕ (hat y)
        three north y = refl
        three south y = refl
        three (merid a i) y j = Kn→ΩKn+1 10 (two a y j) i

        four : (a : S₊ 4) (y : S₊ 8) →
          ↑Sⁿ×Sᵐ→Kₙ₊ₘ 2 7 (↑Sⁿ×Sᵐ→Kₙ₊ₘ 1 7 (↑Sⁿ×Sᵐ→Kₙ₊ₘ 0 7 (Hⁿ-S¹×Sⁿ→Hⁿ-Sⁿ 7 hat))) a y
          ≡ _⌣ₖ_ {n = 4} {m = 8} Tr.∣ a ∣ₕ (hat y)
        four north y = refl
        four south y = refl
        four (merid a i) y j = Kn→ΩKn+1 11 (three a y j) i

    functional : GroupHom (coHomGr 12 (typ Triple)) ℤGroup
    functional = compGroupHom (coHomMorph 12 restrict)
      (compGroupHom desuspend-product (compGroupHom (coHomMorph 8 compare) binary))

    -- A formula on literal product letters determines a primitive top class.
    triple-evaluates-one : (f : typ Triple → coHomK 12) →
      ((x y z : typ S) → f (P.inr (x , P.inr (y , z))) ≡
        fst unit x ⌣ₖ (fst unit y ⌣ₖ fst unit z)) →
      fst functional ST.∣ f ∣₂ ≡ pos 1
    triple-evaluates-one f on-letters =
      cong (λ t → fst binary (coHomFun 8 compare (fst desuspend-product t)))
        (cong ST.∣_∣₂ (funExt λ { (x , t) → cong (λ h → h (invEq coord t)) (extend x) }) ∙ sym lift-path)
      ∙ cong (λ t → fst binary (coHomFun 8 compare t)) (Iso.ret (fst leftmost) ST.∣ hat ∣₂)
      ∙ cong (fst binary) (cong ST.∣_∣₂ (funExt λ { (y , z) →
        cong (fst inner) (retEq coord (P.inr (y , z))) ∙ inner-letters y z }))
      ∙ Cross.cross-unit
      where
      extend : (x : typ S) → (λ t → f (P.inr (x , t))) ≡ (λ t → fst unit x ⌣ₖ fst inner t)
      extend x = ⋀→Homogeneous≡ (λ y → sym (isHomogeneousKn 12 _) ∙ isHomogeneousKn 12 y)
        (λ y z → on-letters x y z ∙ cong (fst unit x ⌣ₖ_) (sym (inner-letters y z)))

open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Int using (ℤ; pos; abs; abs·; _·_)
open import Cubical.Data.Nat using (ℕ; zero; suc; snotz; injSuc; 0≡m·0)
import Cubical.Data.Nat as Nat
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Susp using (congSuspIso; suspFun)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.James.Base as W
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·ℤ)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ)
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
import StemSeven.JamesBoundary as B
import StemSeven.JamesTopSmash as S
import StemSeven.JamesTopDisk as Disk
import StemSeven.JamesProduct as T

open import Cubical.HITs.SmashProduct using (⋀≃)
open import Cubical.Foundations.Equiv using (equivToIso; idEquiv)
open import StemSeven.JamesDimension using (dim-stage₂)
import Cubical.HITs.James.Inductive.Base as I

γ : B.Stage.𝕁 3 → coHomK 12
γ = T.cubic ∘ T.as-words

private
  u : S₊ 4 → coHomK 4
  u = Tr.∣_∣ₕ
  oneQ : (z : S₊ 4) → T.quadratic (z W.∷ W.[]) ≡ 0ₖ 8
  oneQ z = rUnitₖ 8 _ ∙ ⌣ₖ-0ₖ 4 4 (u z)
  twoQ : (y z : S₊ 4) → T.quadratic (y W.∷ z W.∷ W.[]) ≡ u y ⌣ₖ u z
  twoQ y z = cong₂ _+ₖ_ (cong (u y ⌣ₖ_) (rUnitₖ 4 _)) (oneQ z) ∙ rUnitₖ 8 _
  oneC : (z : S₊ 4) → T.cubic (z W.∷ W.[]) ≡ 0ₖ 12
  oneC z = rUnitₖ 12 _ ∙ ⌣ₖ-0ₖ 4 8 (u z)
  twoC : (y z : S₊ 4) → T.cubic (y W.∷ z W.∷ W.[]) ≡ 0ₖ 12
  twoC y z = cong₂ _+ₖ_ (cong (u y ⌣ₖ_) (oneQ z) ∙ ⌣ₖ-0ₖ 4 8 _) (oneC z) ∙ rUnitₖ 12 _
  threeC : (x y z : S₊ 4) → γ (T.finite-word (x , y , z)) ≡ u x ⌣ₖ (u y ⌣ₖ u z)
  threeC x y z = cong T.cubic (T.three-letters-agree (x , y , z)) ∙
    cong₂ _+ₖ_ (cong (u x ⌣ₖ_) (twoQ y z)) (twoC y z) ∙ rUnitₖ 12 _

  chart : Iso (typ S.Triple) (S₊ 12)
  chart = compIso (equivToIso (⋀≃ (idEquiv _ , refl) (isoToEquiv (SphereSmashIso 4 4) , refl))) (SphereSmashIso 4 8)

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

  degree = Hⁿ-Sⁿ≅ℤ 11

-- The integral value is evaluated on the literal relative three-disk.
disk-value : (typ Disk.Q → coHomK 12) → ℤ
disk-value f = Iso.fun (fst degree) ST.∣ f ∘ Disk.top ∣₂

disk-unit : (f : typ Disk.Q → coHomK 12) →
  ((w : B.Stage.𝕁 3) → f (S.cell 2 w) ≡ γ w) → abs (disk-value f) ≡ 1
disk-unit f on-word = PT.rec (Nat.isSetℕ _ _) choose (Disk.top-covers-twelve (fst S.triple ∘ Iso.inv chart))
  where
  choose : Σ[ a ∈ (S₊ 11 → S₊ 11) ] (Disk.top ∘ suspFun a ≡ fst S.triple ∘ Iso.inv chart) →
    abs (disk-value f) ≡ 1
  choose (a , agreed) = integral-unit test (disk-value f)
    (cong (fst pair) (Iso.ret (fst degree) ST.∣ f ∘ Disk.top ∣₂)
    ∙ cong (fst JamesSmashDegree.functional) (cong ST.∣_∣₂ (funExt λ w → cong f
      (cong (λ g → g (Iso.fun chart w)) agreed ∙ cong (fst S.triple) (Iso.ret chart w))))
    ∙ JamesSmashDegree.triple-evaluates-one (f ∘ fst S.triple)
      (λ x y z → on-word (T.finite-word (x , y , z)) ∙ threeC x y z))
    where
    pair = compGroupHom (coHomMorph 12 (suspFun a ∘ Iso.fun chart)) JamesSmashDegree.functional
    test = compGroupHom (GroupIso→GroupHom (invGroupIso degree)) pair

descended-cubic : PT.∥ Σ[ f ∈ (typ Disk.Q → coHomK 12) ]
  ((w : B.Stage.𝕁 3) → f (S.cell 2 w) ≡ γ w) ∥₁
descended-cubic = PT.map extend (dim-stage₂ (λ w → 0ₖ 12 ≡ γ (I.incl w)) (λ w →
  isConnectedSubtr 9 3 (isConnectedPath 12 (isConnectedKn 11) _ _)))
  where
  extend : ((w : B.Stage.𝕁 2) → 0ₖ 12 ≡ γ (I.incl w)) →
    Σ[ f ∈ (typ Disk.Q → coHomK 12) ] ((w : _) → f (S.cell 2 w) ≡ γ w)
  extend null = f , λ _ → refl
    where
    f : typ Disk.Q → coHomK 12
    f (P.inl _) = 0ₖ 12
    f (P.inr w) = γ w
    f (P.push w i) = null w i
