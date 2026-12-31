{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyConeGenerator where

-- Every compatible pair of tracks for 2η and cν yields an extension
-- of κ. All such extensions, with either track arbitrary, give a
-- generator of the 2-primary twentieth stem and satisfy 4g = κν².
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
open import DyadicPowers using (module Op; dyadic; natural)
open import StableTower
open import KappaTowerFactor using (κ)
open import KappaNuSquare using (X; κν²; period; nonzero)
open import TwentyBinary using (K; bound; eight)
open import TwentyBinaryChart using (Chart; module P; module M; w; fourth)
open import TwentyConeRepresentative using (module At; Track; S; Member)
open import TwentyConeDetection using (Primitive)
import TwentyConePeriods as Periods
import TwentyConeDetection as Detection
import EtaStarChoice
import FourteenDepth
import KappaNuStable
import KappaThirdStage
import StableTimeline
open ST using (∣_∣₂)
open IsGroupHom

Bracket : fst X → Type₀
Bracket = Member κ

module Axis (x : fst X) (p : Primitive x) (t : dyadic X 3 x ≡ Op.1g X) where
  private
    module C = M.Given {G = K} bound (fst P.binary x) (eight (fst P.binary x)) p
      using (chart; first; unique)
    abstract
      order : Op.twice K w ≡ Op.1g K
      order = sym (pres· (snd P.binary) κν² κν²) ∙ cong (fst P.binary) period ∙ pres1 (snd P.binary)

      live : ¬ (w ≡ Op.1g K)
      live e = nonzero (sym (P.read κν² T.∣ 1 , period ∣₁) ∙ cong (fst P.put) e ∙ pres1 (snd P.put))

  chart : Chart
  chart = C.chart , C.unique w order live

  abstract
    generator : fst P.put (fst (fst (fst chart)) M.one) ≡ x
    generator = cong (fst P.put) C.first ∙ P.read x T.∣ 3 , t ∣₁

    multiple : dyadic X 2 x ≡ κν²
    multiple = cong (dyadic X 2) (sym generator) ∙ fourth chart

module Fixed (r : Track) (q : At.M.Right r) where
  module A = At r
  Valid : (A.D →∙ S) → Type₀
  Valid b = ∣ A.Along.bottom b ∣₂ ≡ κ
  value : (A.D →∙ S) → fst X
  value b = ∣ A.Along.value b q ∣₂
  Witness = Σ[ b ∈ (A.D →∙ S) ] Valid b × Primitive (value b)

  private
    module Over (t : T₁₂) where
      open StableTimeline.Over t using (module B₀; module B₁; module B₂; X₃; h₁)
      open Detection.Over t using (module AtInput; down) renaming (module A to Early)
      open FourteenDepth.Over t KappaNuStable.odd using (f₃)
      abstract
        image : (v : S₊∙ 60 →∙ X₃) → isInIm f₃ ∣ down ∘∙ v ∣₂
        image v = T.∣ ∣ v ∣₂ , cong ∣_∣₂ (sym
          (∘∙-assoc B₀.S.projection (B₁.S.projection ∘∙ B₂.S.projection) v
            ∙ cong (B₀.S.projection ∘∙_) (∘∙-assoc B₁.S.projection B₂.S.projection v))) ∣₁

        refine : (s : Early.Early) (b : A.D →∙ S) →
          ∣ A.Along.bottom b ∣₂ ≡ ∣ down ∘∙ fst s ∣₂ → Primitive (value b) → Witness
        refine s b e p = b , e ∙ KappaThirdStage.Over.identify t _ (image (fst s)) nz , p
          where
          nz : ¬ (∣ down ∘∙ fst s ∣₂ ≡ 1π' 60)
          nz z = p (sym (natural P.binary 2 (value b)) ∙ cong (fst P.binary)
            (Periods.On.four r b q (e ∙ z)) ∙ pres1 (snd P.binary))

        obtain : T.∥ Witness ∥₁
        obtain = T.rec T.squash₁ (λ s → T.map
          (λ { (b , e , p) → refine (fst s) b e p }) (AtInput.exists (fst s) r q)) Early.both

  abstract
    exists : T.∥ Witness ∥₁
    exists = T.rec T.squash₁ Over.obtain exists₁₂

    fourth-power : (b : A.D →∙ S) → Valid b → dyadic X 2 (value b) ≡ κν²
    fourth-power b valid = T.rec (ST.squash₂ _ _) (λ { (b′ , valid′ , p) →
      Periods.On.agree r b q b′ (valid ∙ sym valid′) ∙ Axis.multiple (value b′) p
        (Periods.On.eight r b′ q) }) exists

abstract
  exists : T.∥ Σ[ x ∈ fst X ] Bracket x ∥₁
  exists = T.rec T.squash₁ (λ r → T.rec T.squash₁ (λ q → T.map
    (λ { (b , v , _) → Fixed.value r q b , T.∣ r , T.∣ b , q , v , refl ∣₁ ∣₁ })
    (Fixed.exists r q)) (At.M.right r)) EtaStarChoice.right

  four : (x : fst X) → Bracket x → dyadic X 2 x ≡ κν²
  four x = T.rec (ST.squash₂ _ _) λ { (r , m) → T.rec (ST.squash₂ _ _)
    (λ { (b , q , v , e) → cong (dyadic X 2) (sym e) ∙ Fixed.fourth-power r q b v }) m }

  generates : (x : fst X) → Bracket x → Primitive x
  generates x m z = nonzero (sym (P.read κν² T.∣ 1 , period ∣₁)
    ∙ cong (fst P.put) (cong (fst P.binary) (sym (four x m))
      ∙ natural P.binary 2 x ∙ z) ∙ pres1 (snd P.put))

module Chosen (x : fst X) (m : Bracket x) where
  open Axis x (generates x m) (Periods.eight κ x m) public using (chart; generator; multiple)
