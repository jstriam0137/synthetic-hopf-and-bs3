{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module RhoChoice where

-- A specified integral member of ⟨σ, 2σ, 120ι⟩ and its binary projection.
import TodaExtension

module Products where
  -- σ annihilates the stable eighth stem.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (invEq)
  open import Cubical.Data.Int.Base using (pos)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (1π'; π'∘∙Hom)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import StableStems.Range using (module Stem)
  open import SuspensionComposition using (iterate)
  open import SpectrumCharts using (from-base)
  open SpectrumCharts.Products using (image)
  open import Cubical.Algebra.Group.ZAction using (homPresℤ·; rUnitℤ·)
  open import Cubical.Foundations.Equiv using (retEq)
  import FifteenDecomposables as F
  import FourteenthDescent
  import MarkedSigmaSquare
  import FifteenSigma as S
  import FifteenEtaSquare as T15
  open ST using (∣_∣₂)
  open IsGroupHom

  private
    f = from-base 15 0

  abstract
      base : (x : fst (Stem.G 8 0)) → fst S.post (fst (iterate 17 9 14) x) ≡ 1π' 32
      base x = let y = image 8 7 x
                   i = pos (F.Seven.coefficient S.octonionic)
                   j = pos (F.Axes.j y)
                   v = fst S.post (fst (iterate 17 9 14) x)
               in sym (retEq (fst f) v) ∙ cong (invEq (fst f))
                 (sym (S.evaluate x) ∙ F.sigma S.octonionic y
                   ∙ homPresℤ· F.mapη (j ℤ[ FourteenthDescent.Stable ]· MarkedSigmaSquare.value) i
                   ∙ cong (i ℤ[ F.H ]·_) (homPresℤ· F.mapη MarkedSigmaSquare.value j
                     ∙ cong (j ℤ[ F.H ]·_) T15.section ∙ rUnitℤ· F.H j)
                   ∙ rUnitℤ· F.H i ∙ sym (pres1 (snd f))) ∙ retEq (fst f) _

module Indeterminacy where
  -- σ annihilates the stable eighth stem.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (1π'; π'∘∙Hom)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import StableStems.Range using (module Stem)
  open import SuspensionComposition using (iterate; module Post)
  open import HopfWitnesses using (σ; σ₄₆)
  import IndexedSuspensions as I
  open import SuspensionComposition using (raise)
  open Products using (base)
  open ST using (∣_∣₂)
  open IsGroupHom

  private
    e = Stem.stabilize 8 43
    d = iterate 31 16 29
    g = raise 14 7 9 σ
    abstract
      combine : σ₄₆ ≡ raise 23 16 29 g
      combine = I.Maps.unpack 52 45 σ₄₆ (raise 23 16 29 g) (I.combine 14 7 9 29 σ)

      through : (x : fst (Stem.G 8 0)) → fst (fst e) x ≡
        fst (iterate 31 23 29) (fst (iterate 17 9 14) x)
      through x = I.Classes.unpack 60 52 (fst (fst e) x)
          (fst (iterate 31 23 29) (fst (fst (Stem.stabilize 8 14)) x)) (I.through 8 14 29 x)
        ∙ cong (fst (iterate 31 23 29)) (I.Classes.unpack 31 23
          (fst (fst (Stem.stabilize 8 14)) x) (fst (iterate 17 9 14) x) (I.through 8 0 14 x))

      stable : (x : fst (Stem.G 8 0)) → fst (π'∘∙Hom 60 σ₄₆) (fst (fst e) x) ≡ 1π' 61
      stable x = cong₂ (λ f y → fst (π'∘∙Hom 60 f) y) combine (through x)
        ∙ sym (Post.natural 31 23 16 g 29 (fst (iterate 17 9 14) x))
        ∙ cong (fst d) (base x) ∙ pres1 (snd d)

      onto : (y : fst (Stem.G 8 43)) → fst (π'∘∙Hom 60 σ₄₆) y ≡ 1π' 61
      onto y = cong (fst (π'∘∙Hom 60 σ₄₆)) (sym (secEq (fst e) y)) ∙ stable (invEq (fst e) y)

  abstract
    sigma : (v : S₊∙ 61 →∙ S₊∙ 53) → ∣ σ₄₆ ∘∙ v ∣₂ ≡ 1π' 61
    sigma v = onto ∣ v ∣₂

module SphereTests where
  -- Sphere inputs to the two relative tests.
  open import Cubical.Foundations.Prelude hiding (lower)
  open import Cubical.Foundations.Pointed
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (1π')
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import StableStems.Range using (module Stem)
  open import HopfWitnesses using (σ; σ₄₆; σ₅₃; η₆₀)
  import DoubledCone
  import KappaNuSphere
  import EtaSuspensionBridge
  import FifteenEtaSquare
  import FourteenStable
  import EtaStarChoice as Star
  import RaisedHopf
  import HopfReader
  import StemSeven.SqEight as Eight
  import BS3OctonionicProjection as Oct
  open import Cubical.Data.Nat.Order using (≤-refl)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open ST using (∣_∣₂)
  open IsGroupHom

  sq = σ₄₆ ∘∙ σ₅₃
  module D = DoubledCone.LevelAt 58
  g = σ₅₃ ∘∙ D.two

  private
    module A = RaisedHopf.At 14 7 8 σ ≤-refl (Eight.On.witness σ Oct.spherical)
    module S = Stem 15

  abstract
    sigma54 : HopfReader.At.Detects 54 8 61 (suspMap 59 σ₅₃)
    sigma54 = A.detects 45 (7 , refl)

    clear : ∣ σ₄₆ ∘∙ (σ₅₃ ∘∙ η₆₀) ∣₂ ≡ 1π' 61
    clear = cong ∣_∣₂ (sym (∘∙-assoc σ₄₆ σ₅₃ η₆₀))
      ∙ cong (ST.map (_∘∙ η₆₀)) (sym KappaNuSphere.square)
      ∙ sym (EtaSuspensionBridge.at-stable FourteenStable.σ²)
      ∙ cong (fst (fst (S.stabilize 29))) FifteenEtaSquare.vanishes
      ∙ pres1 (snd (S.stabilize 29))

    right : T.∥ g ∘∙ η₆₀ ≡ const∙ _ _ ∥₁
    right = T.map (λ q → ∘∙-assoc σ₅₃ D.two η₆₀ ∙ cong (σ₅₃ ∘∙_) q
      ∙ constantPointed≡ _ (funExt λ _ → snd σ₅₃)) Star.right

module Representative where
  -- A specified integral representative of ⟨σ,2σ,120ι⟩.
  -- Signed interchange supplies the left null. The right null is
  -- immaterial because σ annihilates the entire eighth stem.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Nat using (ℕ; suc; _·_)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (1π'; π'∘∙Hom)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import MarkedSeventh using (seventh-stem)
  open import StemSeven.Cyclic120 using (module Chart)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import BinaryTowerLES using (V)
  open import HigherStems.ScalarComposition using (degree; source-degree)
  open import HopfWitnesses using (σ₄₆; σ₅₃)
  import EtaStarChoice
  import DoubledCone
  import TodaIndeterminacy
  open ST using (∣_∣₂)
  open IsGroupHom
  X = V 60 (S₊∙ 46)
  module D = DoubledCone.LevelAt 58
  g : S₊∙ 60 →∙ S₊∙ 53
  g = σ₅₃ ∘∙ D.two
  h : S₊∙ 60 →∙ S₊∙ 60
  h = degree 59 120
  module B = TodaIndeterminacy.Spheres σ₄₆ g h
  private
    Y = V 59 (S₊∙ 53)
    module G = GroupStr (snd Y)
  open Indeterminacy public using (sigma)

  private
    abstract
      right-order : (m : ℕ) (a : S₊∙ 60 →∙ S₊∙ 53) → pos (m · 2) ℤ[ Y ]· ∣ a ∣₂ ≡ G.1g →
        ∣ (a ∘∙ D.two) ∘∙ degree 59 m ∣₂ ≡ G.1g
      right-order m a p = source-degree 59 m (a ∘∙ D.two)
        ∙ cong (pos m ℤ[ Y ]·_) (cong ∣_∣₂ (D.double a)
          ∙ cong (∣ a ∣₂ G.·_) (sym (G.·IdR ∣ a ∣₂)))
        ∙ sym (multiply Y ∣ a ∣₂ m 2) ∙ p

      period : (m k : ℕ) → m · 2 ≡ suc k → GroupEquiv (ℤGroup/ suc k) Y →
        T.∥ g ∘∙ degree 59 m ≡ const∙ _ _ ∥₁
      period m k e chart = Iso.fun ST.PathIdTrunc₀Iso
        (right-order m σ₅₃ (subst (λ n → pos n ℤ[ Y ]· ∣ σ₅₃ ∣₂ ≡ G.1g)
          (sym e) (Chart.period k Y chart ∣ σ₅₃ ∣₂)))

  abstract
    left : B.K.LeftNull
    left = sym (∘∙-assoc σ₄₆ σ₅₃ D.two) ∙ EtaStarChoice.left

    right : T.∥ B.K.RightNull ∥₁
    right = period 120 239 refl (seventh-stem 44)

  module Selected = TodaExtension.Specified.At.For σ₄₆ g h sigma left right
  open Selected public using (specified; member) renaming (value to ρ)

open import Cubical.Foundations.Prelude
open import FifteenPrimary using (K; module Sphere)
open Representative public

binary : fst K
binary = fst Sphere.binary ρ
