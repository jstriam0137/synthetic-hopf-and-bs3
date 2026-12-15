{-# OPTIONS --safe --cubical --guardedness #-}
module FirstDetection where

-- The fundamental groupoid of a connected pointed type, presented by π₁.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Foundations.Pointed
open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv; isSurjection)
open import Cubical.Functions.Embedding using (isEmbedding)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.EilenbergMacLane1 as B
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (ΩEM₁Iso)
open import Cubical.Homotopy.Group.Base using (πGr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import FibreCohomology using (Acyclic)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroupStr; AbGroup→Group)
open import Cubical.Algebra.AbGroup.Properties using (_[_]ₜ; multₗHom)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; isPropIsInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; distrℤ·)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (inducedFun-EM₁)

module On (X : Pointed₀) (c : isConnected 2 (typ X)) where
  G = πGr 0 X
  module G = GroupStr (snd G)
  P = Tr.hLevelTrunc 3 (typ X)
  unit : typ X → P
  unit = Tr.∣_∣
  b = unit (pt X)

  decode : Iso (fst G) (b ≡ b)
  decode = compIso Tr.setTruncTrunc2Iso (invIso (Tr.PathIdTruncIso 2))

  mult : (g h : fst G) → Iso.fun decode (g G.· h) ≡ Iso.fun decode g ∙ Iso.fun decode h
  mult = S.elim2 (λ _ _ → isProp→isSet (Tr.isOfHLevelTrunc 3 b b _ _)) (cong-∙ unit)

  realize : B.EM₁ G → P
  realize = B.rec' G (Tr.isOfHLevelTrunc 3) b (Iso.fun decode) mult

  private
    based : isEquiv (cong {x = B.embase} {y = B.embase} realize)
    based = subst isEquiv (funExt λ p → cong (cong realize) (Iso.ret (ΩEM₁Iso G) p))
      (isoToIsEquiv (compIso (ΩEM₁Iso G) decode))

    embedded : isEmbedding realize
    embedded = B.elimProp2 G (λ x y → isPropIsEquiv (cong {x = x} {y = y} realize)) based

    onto : isSurjection realize
    onto = Tr.elim (λ _ → isProp→isOfHLevelSuc 2 T.squash₁)
      (λ x → Tr.rec T.squash₁ (λ p → T.∣ B.embase , cong unit p ∣₁)
        (fst (isConnectedPath 1 c (pt X) x)))

  presentation : B.EM₁ G ≃ P
  presentation = realize , isEmbedding×isSurjection→isEquiv (embedded , onto)

  detect : (comm : (x y : fst G) → x G.· y ≡ y G.· x)
    → Acyclic (typ X) (Group→AbGroup G comm) 1 → isConnected 3 (typ X)
  detect comm ac = realize a , Tr.elim (λ t → isOfHLevelPath 3 (Tr.isOfHLevelTrunc 3) (realize a) t)
    (λ x → cong realize (funExt⁻ eq x) ∙ secEq presentation (unit x))
    where
    liftX : typ X → B.EM₁ G
    liftX x = invEq presentation (unit x)
    pair = fst (equiv-proof ac liftX)
    a = fst pair
    eq = snd pair

  -- Vanishing in degree one kills each homomorphism to the coefficient group.
  annihilate : (A : AbGroup ℓ-zero) → Acyclic (typ X) A 1 →
    (f : GroupHom G (AbGroup→Group A)) → (x : fst G) → fst f x ≡ AbGroupStr.0g (snd A)
  annihilate A ac f x = sym (Iso.sec loops (fst f x))
    ∙ cong (Iso.fun loops) (zero ∙ sym (B.emloop-1g H)) ∙ Iso.sec loops _
    where
    H = AbGroup→Group A
    loops = ΩEM₁Iso H
    induced = inducedFun-EM₁ f
    read : P → B.EM₁ H
    read t = induced (invEq presentation t)
    chosen = fst (equiv-proof ac (λ x → read (unit x)))
    eq : (λ _ → fst chosen) ≡ induced
    eq = funExt λ y → Tr.elim {B = λ t → fst chosen ≡ read t}
      (λ _ → isOfHLevelPath 3 B.emsquash _ _) (funExt⁻ (snd chosen)) (realize y)
      ∙ cong induced (retEq presentation y)
    zero : B.emloop (fst f x) ≡ refl
    zero = subst (λ u → cong u (B.emloop {Group = G} x) ≡ refl) eq refl

  detect-two : (comm : (x y : fst G) → x G.· y ≡ y G.· x)
    → ((x : fst G) → pos 4 ℤ[ G ]· x ≡ G.1g)
    → ((A : AbGroup ℓ-zero) → ((x : fst A) →
       pos 2 ℤ[ AbGroup→Group A ]· x ≡ AbGroupStr.0g (snd A)) → Acyclic (typ X) A 1)
    → isConnected 3 (typ X)
  detect-two comm four ac = detect comm (ac A two)
    where
    A = Group→AbGroup G comm
    D = A [ 2 ]ₜ
    d = multₗHom A (pos 2)
    lift₂ : GroupHom G (AbGroup→Group D)
    fst lift₂ x = fst d x , cong (fst d x G.·_) (G.·IdR _) ∙ sym (distrℤ· G x (pos 2) (pos 2)) ∙ four x
    snd lift₂ = makeIsGroupHom λ x y → Σ≡Prop (isPropIsInKer d) (IsGroupHom.pres· (snd d) x y)
    two : (x : fst A) → pos 2 ℤ[ G ]· x ≡ G.1g
    two x = cong fst (annihilate D (ac D (λ z → Σ≡Prop (isPropIsInKer d) (snd z))) lift₂ x)
