{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TorusTwoLines where

-- Reparametrize the maximal torus by the equivalence determined by CP¹.
-- This avoids choosing a sign for its fundamental class. In the new
-- coordinates both paths to the base point are joins of two copies of L.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Transport using (substEquiv)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rCancel)
open import Cubical.Foundations.Path using (compPathrEquiv)
open import Cubical.Data.Sigma using (Σ-cong-equiv-fst; Σ-cong-equiv-snd; ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Join using (join; inl)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Functions.Fibration using (fiberEquiv)
open import StemSeven.ProjectiveExtension using (module CP; line; total)
open import DiagonalTorus using (T; o; Line)
import SyntheticGeometry.BS3.TorusSource as TS
import TorusSmallRestriction as S

Double : T → Type₀
Double x = join (Line x) (Line x)

private
  symEquiv : ∀ {ℓ} {A : Type ℓ} {a b : A} → (a ≡ b) ≃ (b ≡ a)
  symEquiv = isoToEquiv (iso sym sym (λ _ → refl) (λ _ → refl))

  abstract
    connected : isConnectedFun 4 (CP.classifier 1)
    connected x = Tr.rec isPropIsContr
      (λ p → subst (λ u → isConnected 4 (fiber (CP.classifier 1) u)) p
        (isConnectedRetractFromIso 4 (equivToIso
          (compEquiv (Σ-cong-equiv-snd λ _ → symEquiv) (total 1))) (sphereConnected 3)))
      (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (isConnectedEM {G' = ℤAbGroup} 2)) o x))

  low : Tr.∥ CP.HP 1 ∥ 4 ≃ T
  low = compEquiv (connectedTruncEquiv 4 (CP.classifier 1) connected)
    (Tr.truncIdempotent≃ 4 (hLevelEM ℤAbGroup 2))

  high : Tr.∥ CP.HP 1 ∥ 4 ≃ T
  high = compEquiv (isoToEquiv (Tr.mapCompIso (equivToIso line))) (invEquiv (fst TS.torus-source))

  read : T ≃ T
  read = compEquiv (invEquiv low) high

  match : (u : CP.HP 1) → read .fst (fst u) ≡ S.model (line .fst u)
  match u = cong (high .fst) (retEq low Tr.∣ u ∣)

abstract
  parameter : T ≃ T
  parameter = read

  two-lines : (x : T) → Double x ≃ S.bundle (parameter .fst x)
  two-lines x = compEquiv (invEquiv (fiberEquiv Double x))
    (compEquiv (Σ-cong-equiv-snd λ u → compEquiv (congEquiv read)
      (compPathl (match u))) (Σ-cong-equiv-fst {B = λ z → S.model z ≡ read .fst x} line))
    where
    compPathl : {a b : T} → a ≡ b → (a ≡ read .fst x) ≃ (b ≡ read .fst x)
    compPathl p = substEquiv (λ w → w ≡ read .fst x) p

module Pull {ℓ : Level} (B : Pointed ℓ) (i : T → typ B)
  (restriction : (x : T) → S.bundle x ≃ (i x ≡ pt B)) where
  t : T → typ B
  t x = i (fst parameter x)

  left : (x : T) → Double x ≃ (t x ≡ pt B)
  left x = compEquiv (two-lines x) (restriction (fst parameter x))

  right : (x : T) → Double x ≃ (pt B ≡ t x)
  right x = compEquiv (left x) symEquiv

  base : t o ≡ pt B
  base = left o .fst (inl refl)

  private
    total-map : CP.HP 1 ≃ fiber t (t o)
    total-map = Σ-cong-equiv-snd λ x → compEquiv (left x) (compPathrEquiv (sym base))

    chart : CP.HP∙ 1 ≃∙ S₊∙ 2
    chart = line , refl

  sphere : S₊∙ 2 ≃∙ (fiber t (t o) , (o , refl))
  sphere = compEquiv∙ (invEquiv∙ chart) (total-map , ΣPathP (refl , rCancel base))
