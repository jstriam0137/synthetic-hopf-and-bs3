{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ThreeCellNormalized where

-- An actual choice of the track 2 η₆₀ = 0, determining the
-- three-cell complex and a preferred bottom cohomology class.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import Cubical.Relation.Nullary using (¬_)
import ThreeCellOrigin as Start

private module ThreeCellRise where
  -- A literal coextension of η, and a map out of its cofiber carrying a
  -- marked degree-n class and chosen Sq² and Sq⁴ nullhomotopies.

  open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.HITs.Susp using (north; south; merid; Susp∙; suspFun∙)
  open import Cubical.Homotopy.Group.Base using (∙Π; ∙Π-rUnit)
  open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-suspend)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; Sq⁺-cup-suspend)
  open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
  open import SuspendedProjectiveClass using (K; suspend-null)
  open import SuspensionComposition using (raise)
  open import SuspendedEtaChain using (η₃)
  open import MarkedTripleRise using (twice; Filling; module At)
  import HigherStems.TodaCofiber as Cof
  import EtaDoubleNull
  import Toda

  S : ℕ → Pointed₀
  S d = S₊∙ (suc d)

  X : ℕ → Pointed₀
  X zero = Start.B
  X (suc k) = Susp∙ (typ (X k))

  n : ℕ → ℕ
  n k = suc (k + 2)

  u : (k : ℕ) → X k →∙ K (n k)
  u zero = Start.u
  u (suc k) = cup-suspend (n k) (u k)

  a : (k : ℕ) → S (k + 2) →∙ X k
  a zero = Start.a
  a (suc k) = suspFun∙ (fst (a k))

  η : (k : ℕ) → S (k + 3) →∙ S (k + 2)
  η k = raise 3 2 k η₃

  abstract
    live : (k : ℕ) → ¬ (∣ u k ∘∙ a k ∣₂ ≡ 0ₕ∙ (n k))
    live zero = Start.live
    live (suc k) = Start.preserves (k + 2) (u k) (a k) (live k)

    square : (k i : ℕ) → Sq⁺∙ 3 i ∘∙ Start.u ≡ const∙ _ _ →
      Sq⁺∙ (n k) i ∘∙ u k ≡ const∙ _ _
    square zero i t = t
    square (suc k) i t = Sq⁺-cup-suspend (n k) i (u k)
      ∙ suspend-null (n k + i) (square k i t)

    initial : twice 2 ∘∙ η₃ ≡ const∙ _ _
    initial = cong (λ z → ∙Π (idfun∙ _) z ∘∙ η₃)
      (sym (∙Π-rUnit (idfun∙ (S₊∙ 3)))) ∙ EtaDoubleNull.target 0

    choices : (k : ℕ) → Filling (a k) (twice (k + 2)) (η k)
    choices zero = Start.left , initial , Start.finish _
    choices (suc k) = At.up (a k) (η k) (choices k)

  module Stage (k : ℕ) where
    module T = Toda.Triple (idfun∙ _) (twice (k + 2)) (η k) using (coextension)
    private
      module F = Cof.For (a k) (twice (k + 2)) (η k)
        using (module Middle; coextension; extension; extension-restrict; factorization)
      left = fst (choices k)
    right = fst (snd (choices k))
    c = T.coextension right
    module D = PointedArrow c
      using (Cofiber; quotient; specified-extension; specified-extension-codomain)
    bottom : S (k + 2) →∙ D.Cofiber
    bottom = D.quotient ∘∙ F.Middle.quotient

    private
      abstract
        same : c ≡ F.coextension right
        same = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl)

        null : F.extension left ∘∙ c ≡ const∙ _ _
        null = cong (F.extension left ∘∙_) same ∙ F.factorization left right ∙ snd (snd (choices k))

      map : D.Cofiber →∙ X k
      map = D.specified-extension (F.extension left) null

      abstract
        restrict : map ∘∙ bottom ≡ a k
        restrict = sym (∘∙-assoc map D.quotient F.Middle.quotient)
          ∙ cong (_∘∙ F.Middle.quotient) (D.specified-extension-codomain (F.extension left) null)
          ∙ F.extension-restrict left

    point : D.Cofiber →∙ K (n k)
    point = u k ∘∙ map

    abstract
      reads : ¬ (∣ point ∘∙ bottom ∣₂ ≡ 0ₕ∙ (n k))
      reads q = live k (sym (cong ∣_∣₂ (∘∙-assoc (u k) map bottom ∙ cong (u k ∘∙_) restrict)) ∙ q)

      vanish : (i : ℕ) → Sq⁺∙ 3 i ∘∙ Start.u ≡ const∙ _ _ →
        Sq⁺∙ (n k) i ∘∙ point ≡ const∙ _ _
      vanish i t = sym (∘∙-assoc (Sq⁺∙ (n k) i) (u k) map)
        ∙ cong (_∘∙ map) (square k i t) ∙ constantPointed≡ _ refl

open import SuspendedProjectiveClass using (K)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)

open import MarkedTripleRise using (twice)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)

η₆₀ : S₊∙ 61 →∙ S₊∙ 60
η₆₀ = ThreeCellRise.η 57

module Stage = ThreeCellRise.Stage 57

r : twice 59 ∘∙ η₆₀ ≡ const∙ _ _
r = Stage.right

module M = PointedArrow (twice 59)
module Cone = Stage.D
D = Cone.Cofiber

bottom : S₊∙ 60 →∙ D
bottom = Stage.bottom

x : D →∙ K 60
x = Stage.point

abstract
  live : ¬ (∣ x ∘∙ bottom ∣₂ ≡ 0ₕ∙ 60)
  live = Stage.reads

  null₂ : Sq⁺∙ 60 2 ∘∙ x ≡ const∙ _ _
  null₂ = Stage.vanish 2 Start.two

  null₄ : Sq⁺∙ 60 4 ∘∙ x ≡ const∙ _ _
  null₄ = Stage.vanish 4 Start.four
