{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenSix where

-- The two James coordinates exchange the axis detected by H₆
-- with σ′μη. Every other coordinate is transported by suspension.

private module SeventeenRimAdjustment where
  -- A class on S⁷ whose η-product is a suspension must itself be
  -- a suspension. Indeed the missing axis σ′μ is carried to the
  -- detected σ′μη. Correcting on S⁶ by this desuspended η-product
  -- leaves H₆ unchanged because π₂₂(S¹¹)η₂₂ is zero.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Unit using (tt)
  import Cubical.Data.Empty as Empty
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties using (isSetGroupHom)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import HopfLiftDesuspension using (suspend-composite-at)
  open import SeventeenRimSuspension using (E₆; by-η)
  open import SixteenSelectedCharts using (σ′μ; mark)
  open import SixteenFromFive using (exponent)
  open import SixteenRimForce using (module L)
  open import SeventeenSevenAxis using (H₇; v; read)
  open import ElevenLoopRim using (η)
  open import SevenFibreHopf using (H)
  import SevenRestriction as R
  import SixteenSelectedCharts as Old
  import SixteenFifthMono as Mono
  import SixteenSevenExact as High
  import SixteenSixDouble as Lower
  import SixteenSixExact as Previous
  import SelectedJamesPairs
  import ProjectedBinarySplit
  import StemSeven.EtaPre as Pre
  import TenthComplete as Ten
  import LoopHopf
  import SixBinaryHalves
  import ElevenOrderEight
  open IsGroupHom

  A₆ = π'Gr 22 (S₊∙ 6)
  private
    A₇ = π'Gr 22 (S₊∙ 7)
    η₆ = Pre.With.At.by (η 18) (S₊∙ 6)
    module B = GroupStr (snd A₆)
    module James = SelectedJamesPairs.At.With 4 R.encode R.one R.u R.letter
      using (module On; module Value)
    module Last = James.Value isSetGroupHom (λ h _ → H h 21) using (computes; possible)
    module Now = James.Value isSetGroupHom (λ h _ → H h 22) using (computes; possible)
    module J = LoopHopf.Between (S₊∙ 6) (S₊∙ 12) using (module Right; module With)
    module P = ProjectedBinarySplit.At (π'-comm 21 {A = S₊∙ 7}) Old.H₇
      (Ten.stable 1) σ′μ (exponent σ′μ) mark using (cover; mark; out)

    abstract
      right : (x : fst A₇) → fst H₇ (fst by-η x) ≡
        S.map (_∘∙ η 20) (fst Old.H₇ x)
      right x = T.rec (S.squash₂ _ _) (λ c →
        cong (λ j → fst j (fst by-η x)) (Now.computes c)
        ∙ J.Right.natural 22 21 (η 19) (James.On.h c) x
        ∙ cong (S.map (_∘∙ η 20)) (sym (cong (λ j → fst j x) (Last.computes c))))
        (fst (SelectedJamesPairs.At.connected 4))

      previous : (x : fst A₇) → isInKer Old.H₇ x → isInIm Lower.E₆ x
      previous x t = T.rec T.squash₁ (λ { (h , p , q) → High.At.exact h p x (exponent x)
        (sym (cong (λ j → fst j x) q) ∙ t) }) Last.possible

      descend : (x : fst A₇) → isInKer H₇ (fst by-η x) → isInIm Lower.E₆ x
      descend x t = T.rec T.squash₁ (λ { (i , p) → choose i p }) (P.cover x (exponent x))
        where
        choose : (i : fst (ℤGroup/ 2)) → fst P.out i ≡ fst Old.H₇ x → isInIm Lower.E₆ x
        choose (0 , _) p = previous x (sym p ∙ pres1 (snd P.out))
        choose (1 , _) p = Empty.rec (ElevenOrderEight.nonzero
          (sym read ∙ right σ′μ ∙ cong (S.map (_∘∙ η 20)) (mark ∙ sym P.mark ∙ p)
            ∙ sym (right x) ∙ t))
        choose (2 , ())

      commute : (x : fst Previous.A₆) → fst E₆ (fst η₆ x) ≡ fst by-η (fst Lower.E₆ x)
      commute = S.elim (λ _ → S.isSetPathImplicit) λ g → cong S.∣_∣₂ (suspend-composite-at 21 22 g (η 19))

  abstract
    killed : (x : fst A₆) → isInKer H₇ (fst E₆ x)
    killed x = T.rec (S.squash₂ _ _) (λ { (h , p , q) → cong (λ j → fst j (fst E₆ x)) q
      ∙ J.With.annihilate h (SixBinaryHalves.On.D.j h p) (λ _ → refl) 22 x }) Now.possible

  module On (h : L.James) where
    private
      j = L.H h 21
      module A = GroupStr (snd (π'Gr 23 (S₊∙ 7)))
      module U = GroupStr (snd (π'Gr 22 (S₊∙ 11)))
      abstract
        vanishes : (y : fst Previous.A₆) → isInKer j (fst η₆ y)
        vanishes y = L.Right.natural 21 20 (η 18) h y ∙ Mono.Rim.low _

    abstract
      adjust : ((x : fst A₆) → isInKer E₆ x → isInKer j x) →
        (x : fst A₆) → isInIm by-η (fst E₆ x) → isInKer j x
      adjust z x = T.rec (S.squash₂ _ _) (λ { (v , q) → T.rec (S.squash₂ _ _)
        (λ { (y , p) → correct (fst η₆ y) (commute y ∙ cong (fst by-η) p ∙ q) (vanishes y) })
        (descend v (cong (fst H₇) q ∙ killed x)) })
        where
        correct : (u : fst A₆) → fst E₆ u ≡ fst E₆ x → isInKer j u → isInKer j x
        correct u p r = sym (U.·IdL _) ∙ cong (U._· fst j x)
          (sym (U.·InvL (fst j u)) ∙ cong (U.inv (fst j u) U.·_) r ∙ U.·IdR _
            ∙ sym (presinv (snd j) u))
          ∙ sym (pres· (snd j) (B.inv u) x)
          ∙ z (B.inv u B.· x) (pres· (snd E₆) _ x
            ∙ cong (A._· fst E₆ x) (presinv (snd E₆) u ∙ cong A.inv p) ∙ A.·InvL _)

private module SeventeenSixChart where
  -- H₆ on ker E₆ exchanges the boundary of the Whitehead square
  -- of S¹³ with the missing σ′μη axis on S⁷. The normalized map
  -- agrees with E₆ on its entire desuspended subgroup.

  open import Cubical.Foundations.Prelude
  import Cubical.HITs.PropositionalTruncation as T

  private module BinaryKernelDetector where
    -- A binary detector nonzero on ker E gives its exact coordinate
    -- when ker E is covered by one binary boundary. The argument
    -- works before choosing a lift through an injective comparison.
    open import Cubical.Foundations.Equiv using (invEq; secEq)
    open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.Data.Fin.Base using (fone)
    open import Cubical.Relation.Nullary using (¬_)
    import Cubical.Data.Empty as Empty
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
    open IsGroupHom

    Bit = ℤGroup/ 2

    module At {X Y U Z : Group₀} (E : GroupHom X Y) (f : GroupHom X Bit)
      (i : GroupHom X U) (inj : isInjective i) (d : GroupHom Z U) (e : GroupEquiv Bit Z)
      (previous : (x : fst X) → isInKer E x → isInIm d (fst i x))
      (killed : (x : fst X) → isInIm d (fst i x) → isInKer E x)
      (lifts : (z : fst Z) → isInIm i (fst d z))
      (nonzero : ¬ ((x : fst X) → isInKer E x → isInKer f x)) where
      private
        module A = GroupStr (snd X)
        a = fst (fst e) fone
        module With (x : fst X) (p : fst i x ≡ fst d a) where
          abstract
            cases : (y : fst X) → isInKer E y → T.∥ (y ≡ A.1g) ⊎ (y ≡ x) ∥₁
            cases y t = T.map (λ { (z , q) → bit (invEq (fst e) z)
              (cong (fst d) (secEq (fst e) z) ∙ q) }) (previous y t)
              where
              bit : (k : fst Bit) → fst d (fst (fst e) k) ≡ fst i y → (y ≡ A.1g) ⊎ (y ≡ x)
              bit (0 , _) q = inl (inj y (sym q ∙ cong (fst d) (pres1 (snd e)) ∙ pres1 (snd d)))
              bit (1 , _) q = inr (isInjective→isMono i inj (sym q ∙ sym p))
              bit (2 , ())

            live : ¬ isInKer f x
            live z = nonzero λ y t → T.rec (GroupStr.is-set (snd Bit) _ _)
              (Sum.rec (λ r → cong (fst f) r ∙ pres1 (snd f)) (λ r → cong (fst f) r ∙ z)) (cases y t)

            one : fst f x ≡ fone
            one = ℤ/2-elim {A = λ k → fst f x ≡ k → fst f x ≡ fone}
              (λ r → Empty.rec (live r)) (λ r → r) (fst f x) refl

            cancel : (y : fst X) → isInKer f y → isInKer E y → y ≡ A.1g
            cancel y z t = T.rec (A.is-set _ _)
              (Sum.rec (λ r → r) (λ r → Empty.rec (live (cong (fst f) (sym r) ∙ z)))) (cases y t)

      abstract
        cancel : (x : fst X) → isInKer f x → isInKer E x → x ≡ A.1g
        cancel x t p = T.rec (A.is-set _ _) (λ { (y , q) → With.cancel y q x t p }) (lifts a)

        section : (z : fst Bit) → T.∥ Σ[ x ∈ fst X ] (fst f x ≡ z) × isInKer E x ∥₁
        section (0 , _) = T.∣ A.1g , pres1 (snd f) , pres1 (snd E) ∣₁
        section (1 , _) = T.map (λ { (x , q) → x , With.one x q , killed x T.∣ a , sym q ∣₁ }) (lifts a)
        section (2 , ())

  private module ExchangeByCoordinate where
    -- Exchange two equal-sized pieces of adjacent exact sequences.
    -- The output agrees with E on ker f and carries ker E onto the
    -- specified copy of Z in Y.
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
    open import Cubical.Algebra.Group.Morphisms
    open import StemSeven.TorsionTransfer using (Comm)
    import ComplementExchange
    open IsGroupHom

    module At {X Y Z : Group₀} (c : Comm Y) (E : GroupHom X Y)
      (f : GroupHom X Z) (p : GroupHom Y Z) (s : GroupHom Z Y)
      (kill : (x : fst X) → isInKer p (fst E x))
      (lift-preimage : (y : fst Y) → isInKer p y → isInIm E y)
      (ret : (z : fst Z) → fst p (fst s z) ≡ z)
      (cancel : (x : fst X) → isInKer f x → isInKer E x → x ≡ GroupStr.1g (snd X))
      (section : (z : fst Z) → T.∥ Σ[ x ∈ fst X ] (fst f x ≡ z) × isInKer E x ∥₁) where
      private
        module A = GroupStr (snd Y)
        module B = GroupStr (snd Z)
        module K = ComplementExchange.At c s E f
        abstract
          read : (z : fst Z) (x : fst X) → fst p (fst K.joint (z , x)) ≡ z
          read z x = pres· (snd p) (fst s z) (fst E x) ∙ cong₂ B._·_ (ret z) (kill x) ∙ B.·IdR _

          independent : (z : fst Z) (x : fst X) → isInKer K.joint (z , x) → z ≡ B.1g
          independent z x t = sym (read z x) ∙ cong (fst p) t ∙ pres1 (snd p)

          onto : isSurjective K.joint
          onto y = T.map (λ { (v , t) → (fst p y , v) , cong (u A.·_) t
            ∙ A.·Assoc _ _ _ ∙ cong (A._· y) (A.·InvR u) ∙ A.·IdL _ })
            (lift-preimage (A.inv u A.· y) (pres· (snd p) _ y
              ∙ cong (B._· fst p y) (presinv (snd p) u ∙ cong B.inv (ret _)) ∙ B.·InvL _))
            where
            u : fst Y
            u = fst s (fst p y)

      open K.With onto independent cancel section public
      abstract
        reads : (x : fst X) → fst p (fst (fst chart) x) ≡ fst f x
        reads x = read (fst f x) x

  private module SeventeenRimForce where
    -- The old loop detector remains nonzero even on the suspension
    -- kernel. An extension over J₂(S¹¹) supplies the test classes,
    -- and their suspensions can be removed without changing H₆.
    open import Cubical.Relation.Nullary using (¬_)
    import Cubical.Data.Empty as Empty
    open import Cubical.Algebra.Group.Morphisms using (isInKer)
    open import SixteenRimForce using (module L)
    open import SixteenFifthMono using (module Rim)
    open import SeventeenRimSuspension using (E₆; image)
    open SeventeenRimAdjustment using (A₆; module On)
    import SixteenRimForce
    import SixteenSixDouble as D
    import SixJames

    abstract
      nonzero : (h : SixJames.James) (p : SixJames.Agreement h) →
        ¬ ((x : fst A₆) → isInKer E₆ x → isInKer (L.H h 21) x)
      nonzero h p z = T.rec Empty.isProp⊥ (λ { (w , q) →
        SixteenRimForce.At.restricted h w q Rim.detect (Rim.clear w)
          (λ t a x → On.adjust h z (SixteenRimForce.input t x) (image w (D.Section.zero w) t a x)) })
        (D.On.exists h p)

  open import Cubical.Foundations.Equiv using (secEq)
  import Cubical.Data.Empty
  open import Cubical.Data.Fin.Base using (fone)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties
  open import StemThree.CyclicPower using (module Generated)
  open import GeneratedFrames using (Generated)
  open import RelativeMultiple using (Killed)
  open import BinaryFlagChart using (Bit; Four)
  open import SeventeenSixExact using (A₅; A₆; Y; E₅; H; module On)
  open import SeventeenSixComparison using (A₇; E₆; module Cup)
  open import SeventeenSixExponent using (V; Odd; module Twelve; high)
  open import SeventeenSevenAxis using (v; period)
  open import SeventeenEighthPassage using (A₉; E₈)
  import SixRestriction as F
  import SevenRestriction as R
  import SevenFibreHopf
  import SelectedJamesPairs
  import SeventeenSevenKernel as Prior
  import SeventeenSevenChart

  import SeventeenSixComparison
  import SeventeenSixExponent

  import PeriodCharts as P
  open IsGroupHom

  private
    module James = SelectedJamesPairs.At.With 3 F.encode F.one F.u F.letter
    module Chosen = James.Value isSetGroupHom (λ h _ → H h)
    module Last = SelectedJamesPairs.At.With 4 R.encode R.one R.u R.letter
    module Previous = Last.Value isSetGroupHom (λ h _ → SevenFibreHopf.H h 22)
    module A = GroupStr (snd A₇)
    axis = Generated.hom A₇ v 1 period

  H₆ : GroupHom A₆ Y
  H₆ = Chosen.value
  coordinate : GroupHom A₆ Bit
  coordinate = compGroupHom H₆ (GroupEquiv→GroupHom (invGroupEquiv Twelve.eleven))

  abstract
    forget : (x : fst A₆) → isInKer coordinate x → isInKer H₆ x
    forget x p = sym (secEq (fst Twelve.eleven) (fst H₆ x))
      ∙ cong (fst (fst Twelve.eleven)) p ∙ pres1 (snd Twelve.eleven)

    exact : (x : fst A₆) → isInKer coordinate x → isInIm E₅ x
    exact x p = T.rec T.squash₁ (λ { (h , a , q) → On.exact h a x
      (sym (cong (λ j → fst j x) q) ∙ forget x p) }) Chosen.possible

    killed : (x : fst A₅) → isInKer coordinate (fst E₅ x)
    killed x = T.rec (GroupStr.is-set (snd Bit) _ _) (λ { (h , a , q) →
      cong (fst (GroupEquiv→GroupHom (invGroupEquiv Twelve.eleven)))
        (cong (λ j → fst j (fst E₅ x)) q ∙ On.annihilate h a x)
      ∙ pres1 (snd (invGroupEquiv Twelve.eleven)) }) Chosen.possible

  module Given (gen : Generated V) (odd : Odd) (gen₇ : Generated Prior.V)
    (odd₇ : Prior.M.Odd) (onto : isSurjective E₈) (nine : GroupEquiv Four A₉) where
    module Seven = SeventeenSevenChart.Given gen₇ odd₇ onto nine
    private
      module Bound = SeventeenSixExponent.Given gen odd Seven.exponent
      abstract
        nonzero : ((x : fst A₆) → isInKer E₆ x → isInKer coordinate x) → Cubical.Data.Empty.⊥
        nonzero z = T.rec Cubical.Data.Empty.isProp⊥ (λ { (h , p , q) → SeventeenRimForce.nonzero h p
          (λ x t → sym (cong (λ j → fst j x) q) ∙ forget x (z x t)) }) Chosen.possible

      module Over (h : Cup.James) (p : Cup.Agreement R.encode R.u h) where
        open Bound.At h p using (module J; module K; injective)
        module D = BinaryKernelDetector.At E₆ coordinate J.i injective J.d Twelve.thirteen
          J.previous J.killed K.lifts nonzero
        open D public using (cancel; section)

      abstract
        cancel : (x : fst A₆) → isInKer coordinate x → isInKer E₆ x → x ≡ 1π' 23
        cancel x t p = T.rec (S.squash₂ _ _) (λ { (h , a , _) → Over.cancel h a x t p }) Previous.possible

        section : (z : fst Bit) → T.∥ Σ[ x ∈ fst A₆ ] (fst coordinate x ≡ z) × isInKer E₆ x ∥₁
        section z = T.rec T.squash₁ (λ { (h , p , _) → Over.section h p z }) Previous.possible

        annihilate : (x : fst A₆) → isInKer Seven.coordinate (fst E₆ x)
        annihilate x = Seven.K.Bit.zero _ (SeventeenRimAdjustment.killed x)

        previous : (x : fst A₇) → isInKer Seven.coordinate x → isInIm E₆ x
        previous x t = T.rec T.squash₁ (λ { (h , p , q) →
          SeventeenSixComparison.On.Given.exact h p high x (Seven.exponent x)
            (sym (cong (λ j → fst j x) q) ∙ Seven.K.Bit.forget x t) }) Previous.possible

        right : (z : fst Bit) → fst Seven.coordinate (fst axis z) ≡ z
        right (0 , _) = cong (fst Seven.coordinate) (pres1 (snd axis)) ∙ pres1 (snd Seven.coordinate)
        right (1 , _) = cong (fst Seven.coordinate) (A.·IdR v) ∙ Seven.mark
        right (2 , ())

      module B = ExchangeByCoordinate.At (π'-comm 22 {A = S₊∙ 7}) E₆ coordinate Seven.coordinate
        axis annihilate previous right cancel section

    comparison : GroupEquiv A₆ A₇
    comparison = B.chart

    twenty-three-six : GroupEquiv Four A₆
    twenty-three-six = compGroupEquiv Seven.twenty-four-seven (invGroupEquiv comparison)

    abstract
      exponent : Killed 2 A₆
      exponent = P.along 2 (invGroupEquiv comparison) Seven.exponent

      reads : (x : fst A₆) → fst Seven.coordinate (fst (fst comparison) x) ≡ fst coordinate x
      reads = B.reads

      suspension : (x : fst A₅) → fst (fst comparison) (fst E₅ x) ≡ fst E₆ (fst E₅ x)
      suspension x = B.over (fst E₅ x) (killed x)

      marked : (x : fst A₆) → isInKer E₆ x → fst coordinate x ≡ fone → fst (fst comparison) x ≡ v
      marked x t u = B.under x t ∙ cong (fst axis) u ∙ A.·IdR v

open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import BinaryFlagChart using (Four)
open import SeventeenSixExact using (A₆)
open import SeventeenEightOnto using (onto)
open import SeventeenNine using (twenty-six-nine)
open import SeventeenUnstableOdd using (five; seven)
open import OddSphereFiniteness using (module Odd)

module At = SeventeenSixChart.Given (Odd.generated 1 16) five
  (Odd.generated 2 16) seven onto twenty-six-nine

twenty-three-six : GroupEquiv Four A₆
twenty-three-six = At.twenty-three-six

open SeventeenSixChart public using (H₆; coordinate; exact; killed)
open At public using (comparison; exponent; reads; suspension; marked)
