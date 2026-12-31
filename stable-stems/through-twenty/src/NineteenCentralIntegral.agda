{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenCentralIntegral where

-- The two lifted Toda classes realize the stable 2-primary factor.
-- The four unstable axes at S¹² come in two copies of the eighth stem,
-- first via the Whitehead map, then as a section of the James invariant.

private module NineteenTwelveChart where
  -- A marked integral splitting π₃₁(S¹²) = π₃₀(S¹¹) ⊕ (C₂ × C₂).
  -- The last two coordinates are exactly the James invariant expressed
  -- in the stable basis (ν̄, ση).
  open import Cubical.Foundations.Prelude
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
  open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import EighthClassification using (Klein; eighth-stem-at-second)
  open import NineteenElevenColumn using (E₁₁; module Eleven; injective)
  open import NineteenOmegaChoice using (A₁₂; H₁₂; axis; axis-order; axis-image; chart; ω′; invariant; order)
  import KleinSection

  A₁₁ = π'Gr 29 (S₊∙ 11)
  module Chart = KleinSection.Along (π'-comm 29 {A = S₊∙ 12}) E₁₁ H₁₂ injective
    Eleven.suspends Eleven.exact chart ω′ axis order axis-order invariant
    (axis-image ∙ sym (eighth-stem-at-second 11))

  equiv : GroupEquiv (DirProd A₁₁ Klein) A₁₂
  equiv = Chart.equiv
  open Chart public using (section; right; kernel; projects; first-axis; second-axis)

private module NineteenElevenChart where
  -- Split off both marked binary directions, then divide the
  -- complementary factor by two before descending it to S¹¹.

  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties

  private module CyclicPairLifts where
    -- Two lifts with the prescribed periods give an additive lift
    -- from the product of two cyclic groups, including the values
    -- on their distinguished axes.
    open import Cubical.Foundations.Prelude hiding (lift)
    open import Cubical.Data.Nat.Base using (ℕ; _+_)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
    open import Cubical.Algebra.Group.DirProd using (DirProd)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import StemSeven.TorsionTransfer using (Comm)
    open import StemThree.CyclicPower using (module Generated)
    open import ThreeByThree using (Period)
    open import CyclicStabilization using (combine)
    import CyclicAxes
    open IsGroupHom

    module At (m n : ℕ) {A : Group₀} (c : Comm A)
      (x y : fst A) (p : Period (2 + m) A x) (q : Period (2 + n) A y) where
      D = DirProd (ℤGroup/ (2 + m)) (ℤGroup/ (2 + n))
      module Axis = CyclicAxes.With m n {D} idGroupEquiv
      private
        module X = GroupStr (snd A)
        module P = Generated A x (1 + m) p
        module Q = Generated A y (1 + n) q

      lift : GroupHom D A
      lift = combine c P.hom Q.hom

      abstract
        first : fst lift Axis.left ≡ x
        first = cong₂ X._·_ (X.·IdR x) (pres1 (snd Q.hom)) ∙ X.·IdR x

        second : fst lift Axis.right ≡ y
        second = cong₂ X._·_ (pres1 (snd P.hom)) (X.·IdR y) ∙ X.·IdL y

      module Over {B : Group₀} (u : GroupHom A B) (v : GroupHom D B) where
        private module Y = GroupStr (snd B)
        abstract
          hit : fst u x ≡ fst v Axis.left → fst u y ≡ fst v Axis.right →
            (z : fst D) → fst u (fst lift z) ≡ fst v z
          hit h k z = Axis.Map.evaluate (compGroupHom lift u) z
            ∙ cong₂ Y._·_ (cong (pos (Axis.i z) ℤ[ B ]·_) (cong (fst u) first ∙ h))
              (cong (pos (Axis.j z) ℤ[ B ]·_) (cong (fst u) second ∙ k))
            ∙ sym (Axis.Map.evaluate v z)

  private module NineteenElevenKernel where
    -- The two tests at S¹³ are the descended H₁₂ and stabilization.
    -- On a double suspension the first test is zero. Consequently
    -- stabilization on S¹¹ has the same kernel as E on S¹².

    open import Cubical.Foundations.Prelude
    import Cubical.HITs.PropositionalTruncation as T

    private module KernelRestriction where
      -- Compare the kernels of p and q along an inclusion j.
      -- A given parametrization d of ker q can then be transported
      -- back through j with an equation for each generator.
      open import Cubical.Foundations.Equiv using (secEq)
      open import Cubical.Algebra.Group.Base using (Group₀)
      open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
      open IsGroupHom

      module At {A B X Y : Group₀}
        (j : GroupHom A X) (p : GroupHom A B) (q : GroupHom X Y)
        (mono : isInjective j)
        (forward : (x : fst A) → isInKer p x → isInKer q (fst j x))
        (back : (x : fst A) → isInKer q (fst j x) → isInKer p x)
        (covers : (u : fst X) → isInKer q u → isInIm j u) where

        restrict : GroupHom (kerGroup p) (kerGroup q)
        fst restrict (x , e) = fst j x , forward x e
        snd restrict = makeIsGroupHom λ x y → kerGroup≡ q (pres· (snd j) (fst x) (fst y))

        private
          abstract
            inj : isInjective restrict
            inj x t = kerGroup≡ p (mono _ (cong fst t))

            onto : isSurjective restrict
            onto (u , e) = T.map (λ { (v , t) →
              (v , back v (subst (isInKer q) (sym t) e)) , kerGroup≡ q t }) (covers u e)

        comparison : GroupEquiv (kerGroup p) (kerGroup q)
        comparison = BijectionIsoToGroupEquiv (bijIso restrict inj onto)

        module From {D : Group₀} (d : GroupHom D X) (injection : isInjective d)
            (zero : (w : fst D) → isInKer q (fst d w))
            (exact : (x : fst X) → isInKer q x → isInIm d x) where
          private
            include : GroupHom D (kerGroup q)
            fst include w = fst d w , zero w
            snd include = makeIsGroupHom λ u v → kerGroup≡ q (pres· (snd d) u v)

            e : GroupEquiv D (kerGroup q)
            e = BijectionIsoToGroupEquiv (bijIso include (λ w t → injection w (cong fst t))
              (λ x → T.map (λ { (w , t) → w , kerGroup≡ q t }) (exact (fst x) (snd x))))

          chart : GroupEquiv D (kerGroup p)
          chart = compGroupEquiv e (invGroupEquiv comparison)

          abstract
            reads : (w : fst D) → fst j (fst (fst (fst chart) w)) ≡ fst d w
            reads w = cong fst (secEq (fst comparison) (fst include w))

    open import Cubical.Foundations.Equiv using (invEq; secEq)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
    open import Cubical.Data.Sigma using (≡-×)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Subgroup using (kerGroup)
    open import SuspensionComposition using (iterate)
    open import StableStems.Range using (module Stem)
    open import ThreeByThree using (send; Period)
    open import PeriodCharts using (along; both; period)
    open import EighthClassification using (Klein; eighth-stem)
    open import NineteenElevenColumn using (E₁₁; module Eleven; H₁₂; injective)
    open import NineteenElevenLifts using (up)
    open import NineteenThirteenQuotient using (project; module Full; D)
    open import NineteenUpperSizes using (A; S; P₁₂; E₁₂; module Y)
    open import EighteenTwelveScalar using (vanishes)
    import NineteenTwelveHopf as Low
    import IndexedSuspensions as I

    open IsGroupHom

    private
      module H = GroupStr (snd D)
      abstract
        reads : (x : fst (A 11)) → fst project (fst Low.double x) ≡ fst up x
        reads x = I.Classes.unpack 64 45 _ _ (I.through 19 0 25 (fst (iterate 29 10 10) x))

        forward : (x : fst (A 11)) → isInKer up x → isInKer E₁₂ (fst E₁₁ x)
        forward x t = Full.injective (fst Low.double x) (≡-× (Low.earlier x) (reads x ∙ t))

        back : (x : fst (A 11)) → isInKer E₁₂ (fst E₁₁ x) → isInKer up x
        back x t = sym (reads x) ∙ cong (fst project) t ∙ pres1 (snd project)

        cover : (x : fst (A 12)) → isInKer E₁₂ x → isInIm E₁₁ x
        cover x t = Eleven.exact x (vanishes x t)

      module K = KernelRestriction.At E₁₁ up E₁₂ injective forward back cover

    abstract
      onto : isSurjective up
      onto y = T.rec T.squash₁ (λ { (v , t) →
        T.map (λ { (x , q) → x , sym (reads x) ∙ cong (fst project) (cong (fst E₁₂) q ∙ t) ∙ cong snd read })
          (Eleven.exact v (sym (Low.Read.triangle v) ∙ cong (fst Low.hopf) t ∙ cong fst read)) })
        (Low.twelve u)
        where
        u : fst (A 13)
        u = invEq (fst Full.equiv) (H.1g , y)
        read : fst (fst Full.equiv) u ≡ (H.1g , y)
        read = secEq (fst Full.equiv) (H.1g , y)

      exponent : (x : fst (A 11)) → isInKer up x → Period 2 (A 11) x
      exponent x t = injective _ (homPresℤ· E₁₁ x (pos 2)
        ∙ T.rec (ST.squash₂ _ _) (λ { (u , q) → subst (Period 2 (A 12)) q
            (send {n = 2} P₁₂ u (along 2 (eighth-stem 13) (both 2 (period 1 1) (period 1 1)) u)) })
          (Y.Current.preimage (3 , refl) (2 , refl) (fst E₁₁ x) (forward x t)))

    module From (mono : isInjective P₁₂) where
      private module W = K.From P₁₂ mono Y.Current.killed (Y.Current.preimage (3 , refl) (2 , refl))
      kernel : GroupEquiv Klein (kerGroup up)
      kernel = compGroupEquiv (eighth-stem 13) W.chart

      abstract
        identifies : (z : fst Klein) → fst E₁₁ (fst (fst (fst kernel) z)) ≡
          fst P₁₂ (fst (fst (eighth-stem 13)) z)
        identifies z = W.reads _

  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Sigma using (Σ≡Prop; ≡-×)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import HigherBinary using (module Stem19)
  open import ChosenCharts using (_⊕_)
  open import EighthClassification using (Klein; eighth-stem)
  open import NineteenUpperSizes using (A; c; S; P₁₂)
  open import NineteenElevenColumn using (E₁₁)
  open import NineteenElevenLifts using (up; ξ₁₁; σ̄₁₁; ξ-up; σ-up; order-eight; order-two)
  open import NineteenExactAxis using (module M; i; j)
  open import NineteenSection using (sphere; first; second; a; b)
  module K = NineteenElevenKernel

  import SplitPrimaryLifts
  open IsGroupHom

  Model = Klein ⊕ NineteenSection.Model

  private
    module L = GroupStr (snd Stem19.L)
    module B = CyclicPairLifts.At 6 0 {A 11} (c 11) ξ₁₁ σ̄₁₁ order-eight order-two
    module Z = GroupStr (snd Klein)
    stable : GroupHom M.C S
    stable = compGroupHom ((λ x → x , L.1g) , makeIsGroupHom (λ _ _ → ≡-× refl (sym (L.·IdR _))))
      (GroupEquiv→GroupHom (sphere 25))
    abstract
      halves : (x : fst Stem19.L) → fst (fst Stem19.twice) x ≡ x L.· x
      halves x = Σ≡Prop (λ _ → T.squash₁) refl

      hit : (z : fst M.C) → fst up (fst B.lift z) ≡ fst stable z
      hit = B.Over.hit up stable (ξ-up ∙ sym first) (σ-up ∙ sym second)

  module From (mono : isInjective P₁₂) where
    private
      module W = K.From mono
      module R = SplitPrimaryLifts.Dyadic 1 (c 11) up K.onto W.kernel K.exponent
        (sphere 25) Stem19.twice halves B.lift hit

    thirty-eleven : GroupEquiv Model (A 11)
    thirty-eleven = R.chart

    abstract
      stabilizes : (x : fst Model) → fst up (fst (fst thirty-eleven) x) ≡ fst (fst (sphere 25)) (snd x)
      stabilizes (u , v) = R.projects u v

      square : (z : fst Klein) → fst E₁₁ (fst (fst thirty-eleven) (z , GroupStr.1g (snd M.C) , L.1g)) ≡
        fst P₁₂ (fst (fst (eighth-stem 13)) z)
      square z = cong (fst E₁₁) (R.kernel z) ∙ W.identifies z

      long : fst (fst thirty-eleven) (Z.1g , a) ≡ ξ₁₁
      long = R.primary i ∙ B.first

      short : fst (fst thirty-eleven) (Z.1g , b) ≡ σ̄₁₁
      short = R.primary j ∙ B.second

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; idGroupEquiv; GroupEquivDirProd)
open import ChosenCharts using (_⊕_)
open import EighthClassification using (Klein; eighth-stem)
open import NineteenIntegral using (Model; a; b; odd; assemble; nineteenth-stem)
open import NineteenUpperSizes using (P₁₂)
open import NineteenElevenColumn using (E₁₁)
open import NineteenElevenLifts using (up; ξ₁₁; σ̄₁₁)
open import NineteenOmegaChoice using (H₁₂; chart)
import NineteenTenAscent
import NineteenUpperAscent

module JamesStep = NineteenTwelveChart
open IsGroupHom

module Bounds = NineteenUpperAscent.From NineteenTenAscent.eleven
module L = NineteenElevenChart.From Bounds.twelve-mono

Eleven = Klein ⊕ Model
Twelve = Eleven ⊕ Klein
private
  z = GroupStr.1g (snd Klein)
  inj : GroupEquiv Eleven NineteenElevenChart.Model
  inj = GroupEquivDirProd idGroupEquiv assemble

thirty-eleven : GroupEquiv Eleven (π'Gr 29 (S₊∙ 11))
thirty-eleven = compGroupEquiv inj L.thirty-eleven

thirty-one-twelve : GroupEquiv Twelve (π'Gr 30 (S₊∙ 12))
thirty-one-twelve = compGroupEquiv (GroupEquivDirProd thirty-eleven idGroupEquiv) JamesStep.equiv

abstract
  stabilizes : (x : fst Eleven) → fst up (fst (fst thirty-eleven) x) ≡ fst (fst (nineteenth-stem 25)) (snd x)
  stabilizes x = L.stabilizes (fst (fst inj) x)

  long : fst (fst thirty-eleven) (z , a) ≡ ξ₁₁
  long = cong (fst (fst L.thirty-eleven)) (≡-× refl (≡-× refl (pres1 (snd odd)))) ∙ L.long

  short : fst (fst thirty-eleven) (z , b) ≡ σ̄₁₁
  short = cong (fst (fst L.thirty-eleven)) (≡-× refl (≡-× refl (pres1 (snd odd)))) ∙ L.short

  suspends : (x : fst Eleven) → fst (fst thirty-one-twelve) (x , z) ≡ fst E₁₁ (fst (fst thirty-eleven) x)
  suspends x = JamesStep.kernel (fst (fst thirty-eleven) x)

  square : (v : fst Klein) → fst (fst thirty-one-twelve) ((v , GroupStr.1g (snd Model)) , z) ≡
    fst P₁₂ (fst (fst (eighth-stem 13)) v)
  square v = suspends _ ∙ cong (λ x → fst E₁₁ (fst (fst L.thirty-eleven) (v , x))) (pres1 (snd assemble)) ∙ L.square v

  projects : (x : fst Eleven) (v : fst Klein) → fst H₁₂ (fst (fst thirty-one-twelve) (x , v)) ≡
    fst (fst chart) v
  projects x = JamesStep.projects (fst (fst thirty-eleven) x)
