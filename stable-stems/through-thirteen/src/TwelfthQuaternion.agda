{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthQuaternion where

module Annihilate where
  -- A ninth-stem class on S¹¹ factors either through S¹² or through
  -- the two-cell Moore space on S¹². Thus postcomposition into any
  -- simply connected target whose π₁₂ and π₁₃ vanish kills that class.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Pointed.Properties using (constantPointed≡)
  open import Cubical.Foundations.Equiv using (equivToIso; invEq; retEq)
  open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
  open import Cubical.Foundations.HLevels using (isPropΠ; isOfHLevelRetractFromIso)
  import Cubical.Data.Sum.Base as Sum
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as S
  import Cubical.HITs.Truncation as Tr
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
  open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; botᵣIso)
  open import Cubical.Algebra.Group.Exact using (im∈ker; ker∈im)
  open import Cubical.Algebra.Group.Morphisms using (isInKer)
  open import StableStems.Range using (module Stem)
  open import StableStems.Vanishing using (fourth-stem; fifth-stem)
  open import SpectrumCharts using (G; from-base)
  open SpectrumCharts.Products using (image)
  open import SpectrumPairings using (read; read-class)
  open import NineSpectrum using (module EtaLeft; η; commute)
  open import NineSpectrumCone using (test; at-nine; at-cone; multiply)
  import NineDecomposables as D
  import MooreToda
  import MuReadout
  import LowProducts as P
  import NinthStemCandidate as N
  import HigherStems.TodaCofiber as Toda
  import Puppe
  open S using (∣_∣₂)

  module Cone = Toda.For N.left N.middle N.right
  X = Stem.G 9 0

  module Into (Y : Pointed₀)
    (connected : (p : typ (Ω Y)) → T.∥ p ≡ refl ∥₁)
    (twelve : isContr (π' 12 Y)) (thirteen : isContr (π' 12 (Ω Y))) where

    private
      module M = Puppe.Extension N.middle Y connected twelve thirteen
      e = fst (from-base 9 0)
      r = fst (fst (read 8 1 1))

      abstract
        moore : isContr (Puppe.Maps Cone.Middle.Cofiber Y)
        moore = isOfHLevelRetractFromIso 0 (equivToIso M.equivalence) twelve

    module At (f : S₊∙ 11 →∙ Y) where
      post = π'∘∙Hom 19 f
      private
        abstract
          through : {Z : Pointed₀} → isContr (Puppe.Maps Z Y) →
            (u : Z →∙ S₊∙ 11) (v : S₊∙ 20 →∙ Z) → isInKer post ∣ u ∘∙ v ∣₂
          through {Z} c u v =
            cong ∣_∣₂ (sym (∘∙-assoc f u v))
            ∙ cong (S.map (_∘∙ v)) (isContr→isProp c ∣ f ∘∙ u ∣₂ ∣ const∙ Z Y ∣₂)
            ∙ cong ∣_∣₂ (constantPointed≡ (const∙ Z Y ∘∙ v) refl)

          product : (x : fst X) (y : fst (G 8 1)) → fst multiply y ≡ image 9 0 x → isInKer post x
          product x y p = choose (r y) refl
            where
            choose : (z : π' 19 (S₊∙ 11)) → r y ≡ z → isInKer post x
            choose = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → S.squash₂ _ _)) λ g t →
              cong (fst post) (isoFunInjective (equivToIso e) _ _
                (sym p ∙ sym (commute y) ∙ EtaLeft.evaluate η y (P.η 8) g
                  (read-class 1 8 8 (P.η 0)) t))
              ∙ through twelve (P.η 8) (suspMap 18 g)

          bracket : (x : fst X) → N.Bracket.Member x → isInKer post x
          bracket x m = T.rec (S.squash₂ _ _) (λ { (p , q , t) →
            cong (fst post) (sym t) ∙ through moore (Cone.extension p) (Cone.coextension q) })
            (Cone.present (x , m))

      abstract
        zero : (x : fst X) → isInKer post x
        zero x = Sum.rec
          (λ z → T.rec (S.squash₂ _ _) (λ { (y , p) → product x y p })
            (ker∈im (at-nine a) z))
          (λ g → bracket x (transport (sym (MooreToda.membership x))
            (MuReadout.backward a (g ∙ sym MooreToda.canonical))))
          (D.alternatives (fst test a) (im∈ker (at-cone _) T.∣ a , refl ∣₁))
          where
          a : fst (G 9 0)
          a = image 9 0 x

  private
    abstract
      connected : (p : typ (Ω (S₊∙ 8))) → T.∥ p ≡ refl ∥₁
      connected p = Tr.rec T.squash₁ T.∣_∣₁ (fst (isConnectedPath 1
        (isConnectedSubtr 2 6 (isConnectedPath 8 (sphereConnected 8) _ _)) p refl))

      thirteen : isContr (π' 12 (Ω (S₊∙ 8)))
      thirteen = isOfHLevelRetractFromIso 0 (S.setTruncIso (botᵣIso {A = S₊∙ 7} 12))
        (fifth-stem 1)

  abstract
    vanishes : (f : S₊∙ 11 →∙ S₊∙ 8) (x : π' 20 (S₊∙ 11)) →
      fst (π'∘∙Hom 19 f) x ≡ 1π' 20
    vanishes = Into.At.zero (S₊∙ 8) connected (fourth-stem 2) thirteen

-- The quaternionic Hopf summand in π₁₆(S⁴) dies after three
-- suspensions. Thus on 2-primary classes originating on S⁵ the
-- remaining image on S⁷ comes from the bottom coordinate on S³.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; equivToIso)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StemSeven.FourthStem using (q)
open import SuspensionComposition using (iterate; raise; module Post)
open import UnstableClient using (quaternionic)
open import ThreeByThree using (Period)
import TwelfthLower
open TwelfthLower.AtSix using (A; C; double)
open TwelfthLower.Middle using (seven; E₇)
import TwelfthJamesBoundary
open IsGroupHom

D = π'Gr 14 (S₊∙ 3)
V = π'Gr 15 (S₊∙ 4)
E₃ = iterate 14 2 1
triple = iterate 15 3 3
fourfold = iterate 14 2 4
post = π'∘∙Hom 15 q

private
  module Z = GroupStr (snd C)
  e = fst (quaternionic 14)

abstract
  -- In fact every S¹⁰ → S⁷ kills the entire ninth diagonal at S¹⁰.
  product : (f : S₊∙ 10 →∙ S₊∙ 7) (x : π' 19 (S₊∙ 10)) →
    fst (π'∘∙Hom 18 f) x ≡ 1π' 19
  product f x = isoFunInjective (equivToIso (fst seven)) _ _
    (Post.natural 18 9 6 f 1 x
      ∙ Annihilate.vanishes (raise 9 6 1 f) (fst (iterate 18 9 1) x)
      ∙ sym (pres1 (snd E₇)))

  killed : (x : π' 16 (S₊∙ 7)) → isInKer triple (fst post x)
  killed x = Post.natural 15 6 3 q 3 x
    ∙ product (raise 6 3 3 q) (fst (iterate 15 6 3) x)

  bottom : (x : fst V) → fst triple x ≡ fst fourfold (snd (invEq e x))
  bottom x = let (v , u) = invEq e x in
    cong (fst triple) (sym (secEq e x)) ∙ pres· (snd triple) (fst post v) (fst E₃ u)
      ∙ cong (Z._· fst fourfold u) (killed v) ∙ Z.·IdL _

open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv; makeIsGroupHom; GroupEquiv→GroupHom)
open import ThreeByThree using (send)

private
  project : GroupHom V D
  project = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv (quaternionic 14)))
    (snd , makeIsGroupHom (λ _ _ → refl))

abstract
  reduce : (k : ℕ) (x : fst A) → Period (2 ^ k) A x →
    T.∥ Σ[ u ∈ fst D ] Period (2 ^ suc k) D u × (fst fourfold u ≡ fst double x) ∥₁
  reduce k x t = T.map (λ { (v , r , p) → fst project v , send {n = 2 ^ suc k} project v r ,
    sym (bottom v) ∙ cong (fst double) p }) (TwelfthJamesBoundary.primary k x t)
