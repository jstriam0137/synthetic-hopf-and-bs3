{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenEtaAction where

-- The full right η action from stem eighteen. A Toda shuffle
-- reduces ν*η to a class in stem twelve, and the other binary
-- generator maps to the midpoint of the long axis.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (retEq; invEq)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (1π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import SpectrumCharts using (G; from-base)
open import DivisibleKernel using (module Compare)
open import HigherBinary using (module Stem18)
open import HigherSections using (module Section18)
open import HopfWitnesses using (σ₄₆; σ₅₃; ν₆₀)
open import NuStarPrimary using (A; module P)
open import NuStarStable using (G₁₈; InBracket)
open import NuStarChoice using (ν*; represents)
open import EighteenTail using (d₀)
open import DyadicPowers using (module Op; dyadic; natural)
import StemSeven.EtaPre as Pre
import NineSpectrumShuffle
import EtaStarCone
import VanishingClient
import TwelfthStable
import CyclicAxes
import EighteenEtaReading as Prev
import EighteenBinarySection as Prior
import EighteenMarked as Basis
import NineteenMarked as Mark
import NineteenSection as Sec
import RhoNuBracket as R
open ST using (∣_∣₂)
open IsGroupHom

Y = Stem.G 19 25
by-eta = Pre.With.At.by Prev.η₆₃ (S₊∙ 46)
module Axes = CyclicAxes.With 6 0 Basis.chart
private
  module S = NineSpectrumShuffle.At σ₄₆ (σ₅₃ ∘∙ EtaStarCone.two) ν₆₀ Prev.η₆₃
  module B = GroupStr (snd Y)
  module C = GroupStr (snd Stem18.L)
  apply = compGroupHom P.put by-eta

  abstract
    right : T.∥ S.R.Right ∥₁
    right = Iso.fun ST.PathIdTrunc₀Iso (isContr→isProp (VanishingClient.fourth 54)
      ∣ ν₆₀ ∘∙ Prev.η₆₃ ∣₂ (1π' 64))

    invisible : (x : fst G₁₈) → isInKer P.binary x → isInKer by-eta x
    invisible x h = T.rec (B.is-set _ _) (λ { (v , _ , p) →
      cong (fst by-eta) (sym p) ∙ pres· (snd by-eta) v v ∙ R.eta-two v }) (d₀ x h)

    pullback : (x : fst G₁₈) → fst apply (fst P.binary x) ≡ fst by-eta x
    pullback x = Compare.equal P.binary by-eta invisible (fst P.put (fst P.binary x)) x
      (cong fst (retEq (fst P.chart) (fst P.binary x , C.1g)))

abstract
  bracket : (x : fst G₁₈) → InBracket x → isInKer by-eta x
  bracket x m = S.on-classes (isConnectedSubtr 3 44 (sphereConnected 46)) x (1π' 65)
    m right (λ q r → isContr→isProp (TwelfthStable.stable 39) _ _)
    ∙ cong B.inv (pres1 (snd (π'∘∙Hom 64 σ₄₆))) ∙ GroupTheory.inv1g Y

  nu-star : isInKer apply ν*
  nu-star = T.rec (B.is-set _ _) (λ { (v , m , p) →
    cong (fst apply) (sym p) ∙ pullback v ∙ bracket v m }) represents

  formula : (x : fst G₁₈) → fst by-eta x ≡
    pos (Axes.j (fst P.binary x)) ℤ[ Y ]· dyadic Y 2 Mark.ξ
  formula x = sym (pullback x) ∙ Axes.Map.second apply
    (cong (fst apply) Basis.first ∙ nu-star)
    (cong (fst apply) (Basis.second ∙ sym Prior.identification)
      ∙ pullback Prev.product ∙ sym Mark.four) (fst P.binary x)

module At (k : ℕ) where
  open Sec.At k using (product; up; target; evaluate; ξ; reads-long)
  private
    X = G 18 (suc k)
    Z = G 19 k
    module Q = Section18 (suc k)
    f = GroupEquiv→GroupHom target
    abstract
      same : (x : fst X) → fst P.binary (fst (fst up) x) ≡ fst Q.binary x
      same x = cong (λ z → fst (invEq (fst Stem18.splitting) z))
        (retEq (fst (Stem.stabilize 18 26)) (invEq (fst (from-base 18 (suc k))) x))

  abstract
    action : (x : fst X) → fst product x ≡
      pos (Axes.j (fst Q.binary x)) ℤ[ Z ]· dyadic Z 2 ξ
    action x = sym (retEq (fst target) (fst product x)) ∙ cong (invEq (fst target))
      (evaluate x ∙ formula (fst (fst up) x)
        ∙ cong₂ (λ j y → pos (Axes.j j) ℤ[ Y ]· y) (same x)
            (cong (dyadic Y 2) (sym reads-long) ∙ sym (natural f 2 ξ))
        ∙ sym (homPresℤ· f (dyadic Z 2 ξ) (pos (Axes.j (fst Q.binary x)))))
      ∙ retEq (fst target) (pos (Axes.j (fst Q.binary x)) ℤ[ Z ]· dyadic Z 2 ξ)
