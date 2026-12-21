{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LiftChartSection where

-- The two prescribed choices are recoverable from the resulting
-- charts. On S³ read the second axis, using the first only if the
-- second is b. In the stable eleventh chart isolate the C₉ summand
-- with residue 280 and invert the double transfer by multiplying by 5.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop; ≡-×; discreteΣ)
open import Cubical.Data.Fin.Base using (fzero; fone; fzero≠fone)
open import Cubical.Data.Fin.Properties using (discreteFin)
open import Cubical.Relation.Nullary using (¬_; Discrete; EquivPresDiscrete; Dec; yes; no)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import ChosenCharts using (All; K; C)
open import ElevenStability using (Stable)
open import Cubical.Relation.Nullary.HLevels using (isPropDiscrete)
import Cubical.HITs.PropositionalTruncation as T
import ElevenFive
open import NineDetector using (Choice)
open import NinthSelector using (outside-prop)
open import NineGeometricKernel using (b)
open import ElevenCubic using (A; D)
open import ElevenComplete using (Root)
open import ElevenCanonicalTwo using (candidate)
open import ElevenThreePrimary using (x)
open import ElevenPrimary using (nine)
open import ElevenSixths using (transfer; doubles)
open import ElevenLiftChoice using (charts)
open import StemThree.TwoPrimaryReadout using (multiply)
import NineGeometric
import NinthSearch
import NinthCharts
import ElevenCoordinates
import CubicGenerator as G

-- Only these two charts are needed to recover the choices.
Low = GroupEquiv K NineGeometric.A
High = GroupEquiv (C 504) Stable

private
  module X = GroupStr (snd A)
  module Y = GroupStr (snd NineGeometric.A)

  module Binary (a : Low) where
    e = fst a
    u v : fst K
    u = fone , fzero
    v = fzero , fone
    z = fst e v

    opaque
      different : ¬ (fst e u ≡ z)
      different p = fzero≠fone (cong snd (sym (retEq e u) ∙ cong (invEq e) p ∙ retEq e v))

      reflect : (k : fst K) → fst e k ≡ Y.1g → k ≡ (fzero , fzero)
      reflect k p = sym (retEq e k) ∙ cong (invEq e) (p ∙ sym (IsGroupHom.pres1 (snd a)))
        ∙ retEq e (fzero , fzero)

    select : Dec (z ≡ b) → Choice
    select (yes p) = fst e u , (λ h → fzero≠fone (sym (cong fst (reflect u h)))) ,
      (λ h → different (h ∙ sym p))
    select (no n) = z , (λ h → fzero≠fone (sym (cong snd (reflect v h)))) , n

    opaque
      recovers : (c : Choice) → z ≡ fst c → (p : Dec (z ≡ b)) → select p ≡ c
      recovers c m (yes p) = Empty.rec (snd (snd c) (sym m ∙ p))
      recovers c m (no _) = Σ≡Prop outside-prop m

    choice = select (NinthSearch.discrete z b)

  opaque
    determined : (r s : Root) → x r ≡ x s → r ≡ s
    determined r s p = Σ≡Prop (λ a t u → Σ≡Prop (λ _ → X.is-set _ _)
      (G.independent (a , t) (a , u))) (Σ≡Prop (λ _ → GroupStr.is-set (snd D) _ _) p)

    discrete : Discrete (fst A)
    discrete = T.rec isPropDiscrete (λ u →
      EquivPresDiscrete (fst u) (discreteΣ (discreteΣ discreteFin (λ _ → discreteFin))
        (λ _ → discreteFin))) ElevenFive.classified

  module Cubic (e : High) where
    z : fst A
    z = pos 5 ℤ[ A ]· fst transfer (fst (fst e) (280 , tt))
    agrees = pos 3 ℤ[ A ]· z ≡ G.bottom

    select : Dec agrees → Root
    select (yes p) = G.from-triple z p
    select (no _) = G.from-chart e

    opaque
      recovers : (w : Root) → z ≡ x w → (p : Dec agrees) → select p ≡ w
      recovers w m (yes p) = determined (G.from-triple z p) w m
      recovers w m (no n) = Empty.rec (n (cong (pos 3 ℤ[ A ]·_) m ∙ G.relation w))

    root = select (discrete (pos 3 ℤ[ A ]· z) G.bottom)

  opaque
    axis : (c : Choice) (w : Root) → Cubic.z (All.eleven (charts c w) 0) ≡ x w
    axis c w = cong (pos 5 ℤ[ A ]·_) (cong (fst transfer) (ElevenCoordinates.At.at-three candidate w)
      ∙ doubles (x w)) ∙ sym (multiply A (x w) 5 2)
      ∙ cong (x w X.·_) (nine w) ∙ X.·IdR _

Data = Choice × Root

assemble : Data → All
assemble (c , w) = charts c w

read : Low → High → Data
read a e = Binary.choice a , Cubic.root e

recover : All → Data
recover t = read (All.twelve-three t) (All.eleven t 0)

opaque
  section : (u : Data) → recover (assemble u) ≡ u
  section (c , w) = ≡-×
    (Binary.recovers a c (NinthCharts.Charts.marked c) (NinthSearch.discrete (Binary.z a) b))
    (Cubic.recovers e w (axis c w) (discrete (pos 3 ℤ[ A ]· Cubic.z e) G.bottom))
    where
    a : Low
    a = All.twelve-three (charts c w)
    e : High
    e = All.eleven (charts c w) 0
