{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineCellReflection where

open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; idEquiv; invEquiv; invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; isoFunInjective)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int using (ℤ; pos; negsuc; abs)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (Susp; Susp∙; suspFun; north; south; merid; congSuspEquiv)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; isConnectedSuspMap)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv; isOfHLevelPlus; isOfHLevelPath')
open import Cubical.Foundations.Equiv using (fiber; secEq)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.HITs.Sn using (sphereElim)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.ZCohomology.GroupStructure using (-ₖ_)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import SyntheticGeometry.Cellular.EMRecognition using (connected-truncated-model)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import TorusSmallRestriction using (BT)
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.MooreJamesCell using (R; b)
open import NineCellInversion using (σ; extend; reverses)
open import NineCellThom using (B; o; F)
import NineCellSign

-- Work over the truncation model for K(ℤ,2). There is a comparison
-- to the given bundle over ΩS³, and every eleven-sphere lifts here.
private
  h : Cubical.Foundations.HLevels.isOfHLevel 4 B
  h = Tr.isOfHLevelTrunc 4
  abstract
    c : L → B
    c = Iso.inv (extend h) Tr.∣_∣ₕ

    generator : (s : S₊ 2) → c (fst σ s) ≡ Tr.∣ s ∣ₕ
    generator = funExt⁻ (Iso.sec (extend h) Tr.∣_∣ₕ)

    neg : (x : L) → -ₖ c x ≡ c (sym x)
    neg x = sym (reverses c (generator north) x)

  model = Σ L (F ∘ c)
  v : B → typ BT
  v = Tr.rec (Tr.isOfHLevelTrunc 4) (b ∘ fst σ)

  over : (x : L) → v (c x) ≡ b x
  over = funExt⁻ (isoFunInjective (extend (Tr.isOfHLevelTrunc 4))
    (v ∘ c) b (funExt λ s → cong v (generator s)))

  compare : pt BT ≡ v o → model → R
  compare p (x , q) = x , p ∙ cong v q ∙ over x

  lift : (y : S₊ 11 → L) → T.∥ ((t : S₊ 11) → F (c (y t))) ∥₁
  lift y = Tr.rec T.squash₁ (λ u → T.∣ sphereElim 10 {A = F ∘ c ∘ y}
      (λ i → isOfHLevelPlus 8 (isOfHLevelPath' 3 h o (c (y i)))) u ∣₁)
    (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (isConnectedKn 1)) o (c (y (ptSn 11)))))

  -- In dimension eleven equal classes in the 11-truncation
  -- already imply mere equality of the original sphere maps.
  recover : {X : Type₀} (f g : S₊ 11 → X) →
    ((t : S₊ 11) → Path (Tr.∥ X ∥ 13) Tr.∣ f t ∣ₕ Tr.∣ g t ∣ₕ) → T.∥ f ≡ g ∥₁
  recover {X} f g p = T.map (λ h → funExt (fst ∘ h))
    (Dim.sphere 11 (λ t → fiber (inc t) (w t)) (λ t → conn t (w t)))
    where
    inc : (t : S₊ 11) → f t ≡ g t → Tr.∥ f t ≡ g t ∥ 12
    inc t = Tr.∣_∣ₕ
    w : (t : S₊ 11) → Tr.∥ f t ≡ g t ∥ 12
    w t = Iso.fun (Tr.PathIdTruncIso 12) (p t)
    conn : (t : S₊ 11) → isConnectedFun 12 (inc t)
    conn t = elim.isConnectedPrecompose (inc t) 12 λ P →
      Tr.elim (λ z → snd (P z)) , λ _ → refl

-- Two representatives, one the reversal of the other, can be
-- chosen to have equal projection into any 11-connected quotient.
module On (X : Pointed₀) (cx : isConnected 12 (typ X)) (q : R → typ X) where
  private
    Y : Pointed₀
    Y = Tr.∥ typ X ∥ 13 , Tr.∣ pt X ∣ₕ
    cy : isConnected 12 (typ Y)
    cy = isOfHLevelRespectEquiv 0 (isoToEquiv (Tr.truncOfTruncIso 12 1)) cx
    module Via (A : AbGroup ℓ-zero) (e : EM A 11 ≃ typ Y) where
      module V = NineCellSign.On c neg A
      record-class : typ X → EM A 11
      record-class x = invEq e Tr.∣ x ∣ₕ
      abstract
        detect : (f g : S₊ 11 → typ X) → record-class ∘ f ≡ record-class ∘ g → T.∥ f ≡ g ∥₁
        detect f g eq = recover f g λ t →
          sym (secEq e Tr.∣ f t ∣ₕ) ∙ cong (fst e) (funExt⁻ eq t) ∙ secEq e Tr.∣ g t ∣ₕ
      abstract
        same : (k : model → typ X) (w : S₊ 11 → model) →
          T.∥ k ∘ V.flip ∘ w ≡ k ∘ w ∥₁
        same k w = T.rec T.squash₁ (detect (k ∘ V.flip ∘ w) (k ∘ w))
          (T.map (cong (λ (z : model → EM A 11) → z ∘ w)) (V.fixed (record-class ∘ k)))

    abstract
      chart : Σ[ G ∈ AbGroup ℓ-zero ] (EM∙ G 11 ≃∙ Y)
      chart = connected-truncated-model 9 Y cy (Tr.isOfHLevelTrunc 13)

    open Via (fst chart) (fst (snd chart))

  Result : (S₊ 11 → L) → Type₀
  Result y = T.∥ Σ[ u ∈ (S₊ 11 → R) ] Σ[ w ∈ (S₊ 11 → R) ]
    Σ[ _ ∈ fst ∘ u ≡ y ] Σ[ _ ∈ fst ∘ w ≡ sym ∘ y ] (q ∘ w ≡ q ∘ u) ∥₁

  abstract
    reflect : (y : S₊ 11 → L) → Result y
    reflect y = Tr.rec T.squash₁ (λ p → T.rec T.squash₁
      (λ l → let w = λ t → y t , l t in T.map
        (λ r → compare p ∘ w , compare p ∘ V.flip ∘ w , refl , refl , r) (same (q ∘ compare p) w))
      (lift y)) (fst (isConnectedPath 1 (isConnectedSubtr 2 1
        (isConnectedEM {G' = ℤAbGroup} 2)) (pt BT) (v o)))
