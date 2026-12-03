{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.ColoredJoinTotalLayers where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma using (_×_; Σ-cong-iso-fst; Σ-cong-iso-snd)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
open import Cubical.HITs.Pushout.Properties using (pushoutIso)
open import Cubical.HITs.Wedge.Base using (⋁gen∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; ⋀≃)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import HopfInvariantOne.Geometry.ColoredJoinSkeleton using (skeleton; Stage; step)
open import HopfInvariantOne.Geometry.ColoredJoinCells using (plus; Disk; Face; parameter; Colors)
open import HopfInvariantOne.Geometry.ColoredJoinAttachingMaps using (pair; into; boundary)
import HopfInvariantOne.Geometry.ColoredJoinAttachmentBase as Actual
import HopfInvariantOne.Geometry.ColoredJoinAttachmentInduction as I
import HopfInvariantOne.Geometry.ColoredJoinFacetIncidence as F
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as L
import HopfInvariantOne.Geometry.ColoredJoinParameterFaces as N
import HopfInvariantOne.Geometry.ColoredJoinTotalAttachment as A
import HopfInvariantOne.Geometry.ColoredJoinLayerSummands as S
open import HopfInvariantOne.Geometry.ColoredJoinFacetDegree using (quotient-sphere)

sphere : (s : ℕ) → cofib∙ (into (pair s)) ≃∙ S₊∙ s
sphere s .fst = quotient-sphere s
sphere zero .snd = refl
sphere (suc zero) .snd = refl
sphere (suc (suc s)) .snd = refl

module At (B : Type₀) (b₀ : B) (m s : ℕ) where
  P : B → Type₀
  P b = b₀ ≡ b
  ps : B → Colors
  ps = λ b → L.colors m (P b)
  module H (b : B) = Actual.Actual (ps b) s
  module T = A.Family B {K = H.K} {A = λ b → Stage (skeleton (ps b)) s} {D = H.D}
    {X = λ b → Stage (skeleton (ps b)) (suc s)} H.wall H.face H.named
  module Plus = A.Based T.ta T.te T.total
  module Exc = A.Excision (A.plus-map T.ta) (A.plus-map T.te)
  Total : ℕ → Type₀
  Total q = Σ[ b ∈ B ] Stage (skeleton (ps b)) q
  advance : Total s → Total (suc s)
  advance (b , y) = b , step (skeleton (ps b)) s y
  Layer = cofib∙ (A.plus-map advance)

  Parameters : L.Label m s → Type₀
  Parameters = L.At.Total B b₀
  module Rows = S.Layers (L.Label m s) Parameters (into (pair s))

  private
    reorder : (Z : Type₀) → Iso (Σ[ t ∈ L.Label m s ] Parameters t × Z)
      (Σ[ b ∈ B ] Σ[ t ∈ L.Label m s ] L.Values (P b) t × Z)
    Iso.fun (reorder Z) (t , (b , y) , h) = b , t , y , h
    Iso.inv (reorder Z) (b , t , y , h) = t , (b , y) , h
    Iso.sec (reorder Z) _ = refl
    Iso.ret (reorder Z) _ = refl

    assoc : (b : B) (Z : Type₀) → Iso (Σ[ t ∈ Face (ps b) s ] parameter (ps b) s t × Z)
      (F.Label (ps b) s × Z)
    Iso.fun (assoc b Z) (t , y , z) = (t , y) , z
    Iso.inv (assoc b Z) ((t , y) , z) = t , y , z
    Iso.sec (assoc b Z) _ = refl
    Iso.ret (assoc b Z) _ = refl

  regroup : (Z : Type₀) → Iso (Σ[ t ∈ L.Label m s ] Parameters t × Z)
    (Σ[ b ∈ B ] F.Label (ps b) s × Z)
  regroup Z = compIso (reorder Z) (Σ-cong-iso-snd (λ b →
    compIso (Σ-cong-iso-fst {B = λ t → parameter (ps b) s t × Z} (N.labels m s (P b))) (assoc b Z)))

  private
    K = boundary (pair s)
    D = Disk s
    names = pushoutIso (λ _ → tt) Rows.enter (λ _ → tt) T.te
      (isoToEquiv (regroup K)) (idEquiv Unit) (isoToEquiv (regroup D)) refl refl
  regroup-cofiber : cofib∙ Rows.enter ≃∙ cofib∙ T.te
  regroup-cofiber = (forward , subst isEquiv (funExt agrees) (isoToIsEquiv names)) , refl
    where
    forward : typ (cofib∙ Rows.enter) → typ (cofib∙ T.te)
    forward (inl tt) = inl tt
    forward (inr x) = inr (Iso.fun (regroup D) x)
    forward (push x i) = push (Iso.fun (regroup K) x) i
    agrees : (u : _) → Iso.fun names u ≡ forward u
    agrees (inl tt) = refl
    agrees (inr x) = refl
    agrees (push x i) j = doubleCompPath-filler refl (push (Iso.fun (regroup K) x)) refl (~ j) i

  total-attachment = T.realizes (λ b → I.universal (ps b) s)
  based-attachment = Plus.realizes total-attachment
  excision : cofib∙ (A.plus-map T.te) ≃∙ Layer
  excision = Exc.equivalence Plus.based based-attachment

  normalized : cofib∙ Rows.enter ≃∙ Layer
  normalized .fst = compEquiv (regroup-cofiber .fst)
    (compEquiv (isoToEquiv (invIso (A.Extra.collapse T.te))) (excision .fst))
  normalized .snd = refl

  disk-chart : Layer ≃∙ ⋁gen∙ (L.Label m s) (λ t → plus (Parameters t) ⋀∙ cofib∙ (into (pair s)))
  disk-chart = compEquiv∙ (invEquiv∙ normalized) Rows.chart

  oriented : (t : L.Label m s) → (plus (Parameters t) ⋀∙ cofib∙ (into (pair s)))
    ≃∙ (plus (Parameters t) ⋀∙ S₊∙ s)
  oriented t = ⋀≃ (idEquiv∙ (plus (Parameters t))) (sphere s) , refl

  chart : Layer ≃∙ ⋁gen∙ (L.Label m s) (λ t → plus (Parameters t) ⋀∙ S₊∙ s)
  chart = compEquiv∙ disk-chart (S.Wedges.chart (L.Label m s) oriented)
