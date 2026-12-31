{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EtaKappaCompare where

-- Identify η₃Ex on S³ itself, before taking any suspensions of
-- nullhomotopies. This keeps the path ambiguity in π₂₀(S³).

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import SuspensionComposition using (iterate; raise; module Post)

private module EtaKappaFactor where
  -- The image of η₃Ex on S⁵ factors through the top of the Moore
  -- space defining κ₇. Only nonzero x of order two is used here.

  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import LowProducts using (ν; η)

  private module EtaKappaBottom where
    -- η₅ annihilates π₁₂(S⁶). Read the generator as ν₆² and use
    -- π₉(S⁵) = ⟨ν₅η₈⟩ to avoid choosing a nullhomotopy of η₅ν₆.
    open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
    open import Cubical.Data.Fin.Base using (Fin; fone; fzero)
    import Cubical.Data.Empty as Empty
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
    open import HopfLiftDesuspension using (suspend-composite-at)
    open import UnstableClient using (first-at-one; nine-five; eleven-five; fourth-stem)
    open import StemSeven.FourthStem using (q)
    open import LowProducts using (ν·ν)
    import MarkedSixth
    import SeventeenEtaKappa as K
    import StemSeven.EtaPre as Pre
    open ST using (∣_∣₂)
    open IsGroupHom

    post = π'∘∙Hom 11 (η 2)
    private
      v = ∣ ν 0 ∘∙ ν 3 ∣₂
      rise = iterate 10 4 3
      pre = Pre.With.At.by (ν 3) (S₊∙ 5)

      abstract
        active : ¬ (v ≡ 1π' 11)
        active p = MarkedSixth.nonzero (sym (ν·ν 0)
          ∙ sym (Post.natural 10 7 4 (ν 0) 3 ∣ ν 3 ∣₂)
          ∙ cong (fst rise) p ∙ pres1 (snd rise))

        mark : fst (fst eleven-five) fone ≡ v
        mark = choose (invEq (fst eleven-five) v) (secEq (fst eleven-five) v)
          where
          choose : (i : Fin 2) → fst (fst eleven-five) i ≡ v → fst (fst eleven-five) fone ≡ v
          choose (0 , _) p = Empty.rec (active (sym p ∙ pres1 (snd eleven-five)))
          choose (1 , _) p = p
          choose (2 , ())

        first : fst (fst nine-five) fone ≡ ∣ ν 0 ∘∙ η 5 ∣₂
        first = cong (fst (suspMapπ'Hom {A = S₊∙ 4} 7))
          (cong (fst (π'∘∙Hom 7 q)) (first-at-one 4))
          ∙ cong ∣_∣₂ (suspend-composite-at 6 7 q (η 4))

        vanish : (x : π' 9 (S₊∙ 5)) → isInKer pre x
        vanish x = cong (fst pre) (sym (secEq (fst nine-five) x)) ∙ cases (invEq (fst nine-five) x)
          where
          cases : (i : Fin 2) → isInKer pre (fst (fst nine-five) i)
          cases (0 , _) = cong (fst pre) (pres1 (snd nine-five)) ∙ pres1 (snd pre)
          cases (1 , _) = cong (fst pre) first ∙ cong ∣_∣₂ (∘∙-assoc (ν 0) (η 5) (ν 4))
            ∙ cong (fst (π'∘∙Hom 11 (ν 0))) (isContr→isProp (fourth-stem 2) ∣ η 5 ∘∙ ν 4 ∣₂ (1π' 12))
            ∙ pres1 (snd (π'∘∙Hom 11 (ν 0)))
          cases (2 , ())

        from-five : (x : π' 11 (S₊∙ 5)) → isInKer post (fst K.Descent.s x)
        from-five x = cong (fst post) (cong (fst K.Descent.s) (sym (secEq (fst eleven-five) x)))
          ∙ cases (invEq (fst eleven-five) x)
          where
          cases : (i : Fin 2) → isInKer post (fst K.Descent.s (fst (fst eleven-five) i))
          cases (0 , _) = cong (fst post) (cong (fst K.Descent.s) (pres1 (snd eleven-five))
            ∙ pres1 (snd K.Descent.s)) ∙ pres1 (snd post)
          cases (1 , _) = cong (fst post) (cong (fst K.Descent.s) mark
            ∙ Post.natural 10 7 4 (ν 0) 1 ∣ ν 3 ∣₂)
            ∙ cong ∣_∣₂ (sym (∘∙-assoc (η 2) (ν 1) (ν 4))) ∙ vanish ∣ η 2 ∘∙ ν 1 ∣₂
          cases (2 , ())

    abstract
      killed : (x : π' 12 (S₊∙ 6)) → isInKer post x
      killed x = T.rec (ST.squash₂ _ _) (λ { (v , t) → cong (fst post) (sym t) ∙ from-five v })
        (K.Bottom.onto x)

  open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
  open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
  open import StableStems.Vanishing using (fourth-stem)
  open import SuspensionComposition using (module Along)
  open import SuspendedClasses using (S; up∙; compose)
  import KappaMoore
  open KappaMoore.Cell using (M; d; q; j; α)
  open import KappaSeven using (κ₇)
  open import FifteenFifthInclusion using (x)
  open import SixteenJamesKernel using (u)
  open import HopfLiftDesuspension using (suspend-composite-at)
  import KappaSeven
  import SeventeenEtaKappa as K
  import SixteenFifthMono
  import HigherStems.TodaNaturality as Natural
  import HigherStems.TodaNullVariation as Variation
  import TodaNullFactor
  import SuspendedExtensionFactor

  open ST using (∣_∣₂)

  E² = iterate 18 2 2
  private
    p = π'∘∙Hom 20 (η 2)
    E₅ = iterate 20 4 1
    module X = SuspendedExtensionFactor.At d

    abstract
      hopf : (z : π' 18 (S₊∙ 3)) →
        fst (iterate 17 1 1) (fst (π'∘∙Hom 17 HopfMap) z) ≡
        fst (π'∘∙Hom 18 (η 0)) (fst (iterate 17 2 1) z)
      hopf = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        cong ∣_∣₂ (suspend-composite-at 2 17 HopfMap g)

      same : fst E² u ≡ fst p K.y
      same = cong (fst E²) (hopf x) ∙ Post.natural 18 3 2 (η 0) 2 (fst (iterate 17 2 1) x)
        ∙ isInjective→isMono E₅ SixteenFifthMono.injective
          (Post.natural 20 5 4 (η 2) 1 (fst (iterate 17 2 3) x)
            ∙ cong (fst (π'∘∙Hom 21 (η 3))) (K.four ∙ sym (Post.natural 20 6 5 (η 3) 1 κ₇))
            ∙ sym (Post.natural 20 5 4 (η 2) 1 K.y))

    module At (b : S₊∙ 19 →∙ M) where
      module P = Natural.Post (η 3) (ν 2) (up∙ 1 α) (up∙ 1 b)
      module V = Variation.SameLeftClass (η 3 ∘∙ ν 2) (const∙ _ _) (up∙ 1 α) (up∙ 1 b)
      module F = TodaNullFactor.At {E = S₊∙ 6} (up∙ 1 α) (up∙ 1 b)

      abstract
        factors : P.Source.Member κ₇ →
          T.∥ Σ[ g ∈ (S 2 M →∙ S₊∙ 6) ] ∣ g ∘∙ up∙ 2 b ∣₂ ≡ K.y ∥₁
        factors m = F.factor K.y (V.member (isContr→isProp (fourth-stem 0) _ _)
          K.y (P.member κ₇ m))

        bottom : (g : S 2 M →∙ S₊∙ 6) → ∣ (η 2 ∘∙ g) ∘∙ up∙ 2 j ∣₂ ≡ 1π' 12
        bottom g = cong ∣_∣₂ (∘∙-assoc (η 2) g (up∙ 2 j))
          ∙ EtaKappaBottom.killed ∣ g ∘∙ up∙ 2 j ∣₂

        compare : ∣ b ∣₂ ≡ KappaSeven.Lifted.β →
          (g : S 2 M →∙ S₊∙ 6) → ∣ g ∘∙ up∙ 2 b ∣₂ ≡ K.y →
          (v : S₊∙ 13 →∙ S₊∙ 5) → ∣ v ∘∙ up∙ 2 q ∣₂ ≡ ∣ η 2 ∘∙ g ∣₂ →
          fst E² u ≡ fst (π'∘∙Hom 20 v) (fst KappaSeven.suspension KappaSeven.z)
        compare e g t v r = same ∙ cong (fst p) (sym t)
          ∙ cong ∣_∣₂ (sym (∘∙-assoc (η 2) g (up∙ 2 b)))
          ∙ cong (ST.map (_∘∙ up∙ 2 b)) (sym r)
          ∙ cong ∣_∣₂ (∘∙-assoc v (up∙ 2 q) (up∙ 2 b) ∙ cong (v ∘∙_) (sym (compose 2 q b)))
          ∙ cong (fst (π'∘∙Hom 20 v)) (sym (Along.computes 18 10 2 (q ∘∙ b))
            ∙ cong (fst KappaSeven.suspension) (cong (fst (π'∘∙Hom 18 q)) e))

  abstract
    product : u ≡ fst (π'∘∙Hom 18 (η 0)) (fst (iterate 17 2 1) x)
    product = hopf x

    factor : T.∥ Σ[ v ∈ (S₊∙ 13 →∙ S₊∙ 5) ]
      fst E² u ≡ fst (π'∘∙Hom 20 v) (fst KappaSeven.suspension KappaSeven.z) ∥₁
    factor = T.rec T.squash₁ (λ { (b , e , m) → T.rec T.squash₁
      (λ { (g , t) → T.map (λ { (v , r) → v , At.compare b e g t v r })
        (X.factor 1 (η 2 ∘∙ g) (At.bottom b g)) }) (At.factors b m) }) KappaSeven.bracket

open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Fin.Base using (Fin; fone; fzero)
import Cubical.Data.Empty as Empty
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import LowProducts using (η)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (rUnitℤ·)
open import ThreeByThree using (send; Period)
open import SixteenJamesKernel using (u; order)
open import SixteenEntrance using (comparison; bound)
open import FifteenFifthInclusion using (x)
open EtaKappaFactor using (E²; factor)
open import EpsilonEightImage using (bar; H)
open import Cubical.Data.Sum.Base as Sum using ()
import SixteenJamesKernel as J
import ReflectingJamesReadout as James
import LowClassification as Low
import EpsilonEightImage as Im

import KappaSeven
open ST using (∣_∣₂)
open IsGroupHom

private
  e = fst comparison
  w = KappaSeven.z

  abstract
    cancel : (z : fst H) → Period 2 H z → fst E² u ≡ fst E² z → u ≡ z
    cancel z p t = cong fst (sym (retEq e (u , order)) ∙ cong (invEq e) t ∙ retEq e (z , p))

    nonzero : ¬ (fst E² u ≡ 1π' 21)
    nonzero p = T.rec Empty.isProp⊥ (λ r → J.On.nonzero James.james r bound
      (cancel (1π' 19) (rUnitℤ· H (pos 2)) (p ∙ sym (pres1 (snd E²)))))
      James.comparison

module At (g : S₊∙ 11 →∙ S₊∙ 3) (a : ∣ g ∣₂ ≡ Low.generator) where
  private module A = Im.With g

  private
    abstract
      mark : fst (fst Low.thirteen-five) fone ≡ ∣ raise 10 2 2 g ∣₂
      mark = sym (cong (fst (iterate 10 2 2)) a
        ∙ cong (fst (iterate 11 3 1)) Low.suspend-three ∙ Low.suspend-four)

      identify : (v : S₊∙ 13 →∙ S₊∙ 5) →
        fst E² u ≡ fst (π'∘∙Hom 20 v) (fst KappaSeven.suspension w) →
        fst E² u ≡ fst E² (fst A.post w)
      identify v t = cases (invEq (fst Low.thirteen-five) ∣ v ∣₂)
        (secEq (fst Low.thirteen-five) ∣ v ∣₂)
        where
        action : π' 13 (S₊∙ 5) → π' 21 (S₊∙ 5)
        action = ST.rec ST.squash₂ (λ f → fst (π'∘∙Hom 20 f) (fst KappaSeven.suspension w))
        zero : (y : π' 21 (S₊∙ 13)) → fst (π'∘∙Hom 20 (const∙ (S₊∙ 13) (S₊∙ 5))) y ≡ 1π' 21
        zero = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂ (constantPointed≡ _ refl)
        cases : (i : Fin 2) → fst (fst Low.thirteen-five) i ≡ ∣ v ∣₂ →
          fst E² u ≡ fst E² (fst A.post w)
        cases (0 , _) p = Empty.rec (nonzero (t ∙ cong action (sym p ∙ pres1 (snd Low.thirteen-five))
          ∙ zero (fst KappaSeven.suspension w)))
        cases (1 , _) p = t ∙ cong action (sym p ∙ mark) ∙ sym (Post.natural 18 10 2 g 2 w)
        cases (2 , ())

      read : fst E² u ≡ fst E² A.value
      read = T.rec (ST.squash₂ _ _) (λ { (v , t) → Sum.rec
        (λ zero → Empty.rec (nonzero (identify v t ∙ cong (fst E²) zero ∙ pres1 (snd E²))))
        (λ p → identify v t ∙ cong (fst E²) p) (A.image w) }) factor

  abstract
    product : fst (π'∘∙Hom 18 (η 0)) (fst (iterate 17 2 1) x) ≡ fst A.post bar
    product = sym EtaKappaFactor.product ∙ cancel A.value
      (send {n = 2} A.post bar Im.period) read
