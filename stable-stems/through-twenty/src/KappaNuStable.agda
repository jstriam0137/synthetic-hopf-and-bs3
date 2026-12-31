{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KappaNuStable where

-- Two independent products of order two in the seventeenth stem.
-- The ν-product is canonical. The η-product comes with a choice
-- of Toda representative under propositional truncation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import BinaryTowerLES using (V; module Op)
open import StableTower
open import FiniteBinaryExtensions using (Two)
open import HopfWitnesses using
  (ν₆₀; η₆₂; σ₄₆; σ₅₃; η₆₀; sigma46; sigma53; suspended)
open import StemSeven.Cyclic120 using (module Chart)
open import KappaNuSphere using (X; Y; by-nu; κν; cases; module F)
import StableTimeline
import KappaNuAxis
import FourteenDepth
import AdamsDoubleReadout as Read
open import Cubical.Data.Unit using (tt)
import ThirteenComplete
import EtaStarAxis
import EtaStarStable as Star
open ST using (∣_∣₂)

private
  module A = GroupStr (snd X)
  module B = GroupStr (snd Y)
  Z = V 58 (S₊∙ 46)
  module H = GroupStr (snd Z)
  module C = Chart 2 Z (ThirteenComplete.stable 31) using (period)

abstract
  odd : Op.Odd Z
  odd x q = sym (H.·IdR x) ∙ cong (x H.·_) (sym (cong (x H.·_) (H.·IdR x) ∙ q))
    ∙ C.period x

  two : Two X
  two x = cong (x A.·_) (sym (A.·IdR x)) ∙ F.twice x

private
  abstract
    identify : (x : fst X) → ¬ isInKer by-nu x → fst by-nu x ≡ κν
    identify x nz = decide (cases x)
      where
      decide : (fst by-nu x ≡ B.1g) ⊎ (fst by-nu x ≡ κν) → fst by-nu x ≡ κν
      decide (inl p) = Empty.rec (nz p)
      decide (inr p) = p

Separated : Type
Separated = Σ[ x ∈ fst Star.X ] Star.InBracket x × (¬ isInKer Star.by-eta x)
  × (¬ (fst Star.by-eta x ≡ κν))

module Over (t : T₁₂) where
  open StableTimeline.Over t using (X₀; module B₀; module B₁; X₂; o₂; module B₂; module B₃; X₄)
  open KappaNuAxis.Over t using (f₂; f₄; survives; outside)
  private
    module E = EtaStarAxis.Over t σ₄₆ σ₅₃ η₆₀ sigma46 sigma53 suspended two using (represent; down)
    p₀ = B₀.S.projection
    p₁ = B₁.S.projection
    p₂ = B₂.S.projection
    p₃ = B₃.S.projection
    down : (S₊∙ 60 →∙ X₄) → S₊∙ 60 →∙ X₀
    down u = p₀ ∘∙ (p₁ ∘∙ (p₂ ∘∙ (p₃ ∘∙ u)))

    abstract
      square : (u : S₊∙ 60 →∙ X₄) → fst f₄ ∣ u ∘∙ ν₆₀ ∣₂ ≡ fst by-nu ∣ down u ∣₂
      square u = cong ∣_∣₂
        (cong (λ z → p₀ ∘∙ (p₁ ∘∙ (p₂ ∘∙ z))) (sym (∘∙-assoc p₃ u ν₆₀))
         ∙ cong (λ z → p₀ ∘∙ (p₁ ∘∙ z)) (sym (∘∙-assoc p₂ (p₃ ∘∙ u) ν₆₀))
         ∙ cong (p₀ ∘∙_) (sym (∘∙-assoc p₁ (p₂ ∘∙ (p₃ ∘∙ u)) ν₆₀))
         ∙ sym (∘∙-assoc p₀ (p₁ ∘∙ (p₂ ∘∙ (p₃ ∘∙ u))) ν₆₀))

      eta : (v : S₊∙ 62 →∙ X₂) → fst f₂ ∣ v ∘∙ η₆₂ ∣₂ ≡ fst Star.by-eta ∣ E.down v ∣₂
      eta v = cong ∣_∣₂ (cong (p₀ ∘∙_) (sym (∘∙-assoc p₁ v η₆₂))
        ∙ sym (∘∙-assoc p₀ (p₁ ∘∙ v) η₆₂))

  abstract
    read-nu : (u : S₊∙ 60 →∙ X₄) → (¬ isInKer f₄ ∣ u ∘∙ ν₆₀ ∣₂) →
      fst f₄ ∣ u ∘∙ ν₆₀ ∣₂ ≡ κν
    read-nu u nz = square u ∙ identify ∣ down u ∣₂ (λ h → nz (square u ∙ h))

    detected : T.∥ Σ[ v ∈ π' 63 X₄ ] (¬ isInKer f₄ v) × (fst f₄ v ≡ κν) ∥₁
    detected = T.map (λ { (u , nz) → ∣ u ∘∙ ν₆₀ ∣₂ , survives u nz ,
      read-nu u (survives u nz) })
      (FourteenDepth.Over.hit t odd)

    distinct : (v : S₊∙ 62 →∙ X₂) → Read.At.Reads 60 v ∣ o₂ (8 , tt) ∣₂ →
      (¬ isInKer Star.by-eta ∣ E.down v ∣₂) × (¬ (fst Star.by-eta ∣ E.down v ∣₂ ≡ κν))
    distinct v nz = (λ h → outside v nz (1π' 63) (eta v ∙ h ∙ sym (IsGroupHom.pres1 (snd f₄)))) ,
      (λ h → T.rec Empty.isProp⊥ (λ { (x , _ , p) → outside v nz x (eta v ∙ h ∙ sym p) }) detected)

    independent : T.∥ Separated ∥₁
    independent = T.map (λ { (v , nz , m) → ∣ E.down v ∣₂ , m , distinct v nz }) E.represent

abstract
  nonzero : ¬ (κν ≡ B.1g)
  nonzero p = T.rec Empty.isProp⊥ (λ t → T.rec Empty.isProp⊥
    (λ { (v , nz , e) → nz (e ∙ p) }) (Over.detected t)) exists₁₂

  period : Op.twice Y κν ≡ B.1g
  period = sym (IsGroupHom.pres· (snd by-nu) F.kappa-at F.kappa-at)
    ∙ cong (fst by-nu) (two F.kappa-at) ∙ IsGroupHom.pres1 (snd by-nu)

  independent : T.∥ Separated ∥₁
  independent = T.rec T.squash₁ Over.independent exists₁₂
