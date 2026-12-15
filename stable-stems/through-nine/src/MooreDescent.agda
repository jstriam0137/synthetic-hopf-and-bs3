{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreDescent where

module Halving where
  -- The bottom class of Σ⁹t is killed by 4, so it admits a half
  -- killed by 8 in π₁₅(S¹²) = ℤ/24. That half extends over Σ¹⁰K.
  -- Vanishing of π₁₆(S¹²) then identifies its double on all of Σ¹⁰K.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StableStems.Third using (third-stem)
  open import StableStems.Vanishing using (fourth-stem)
  open import StemSeven.Cyclic120 using (module Chart)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import HigherStems.Ninth using (middle)
  open import LowMooreSource using (K; ν′; four; module Eight)
  import LowMooreAttach as A
  open import LowMooreMu using (Candidate; module Candidate)
  open import SuspensionComposition using (iterate; module Along; module Degree; module StableDegree)
  open import SuspendedCofiber using (up; up∙; up∙-composition)

  private
    Y = S₊∙ 12
    G = π'Gr 14 Y
    D = π'Gr 14 (S₊∙ 15)
    module P = Chart 23 G (third-stem 7)
    module E = SuspendedCofiber.On Eight.degree

    bottom : S₊∙ 15 →∙ up 10 K
    bottom = up∙ 10 Eight.bottom

    abstract
      degree : ∣ up∙ 10 Eight.degree ∣₂ ≡ pos 8 ℤ[ D ]· ∣ idfun∙ (S₊∙ 15) ∣₂
      degree = Degree.preserves 4 10 Eight.degree (pos 8) Eight.mark

      attach : (u : S₊∙ 15 →∙ Y) → pos 8 ℤ[ G ]· ∣ u ∣₂ ≡ 1π' 15 →
        ∣ u ∘∙ up∙ 10 Eight.degree ∣₂ ≡ 1π' 15
      attach u p = cong (fst (π'∘∙Hom 14 u)) degree
        ∙ homPresℤ· (π'∘∙Hom 14 u) ∣ idfun∙ (S₊∙ 15) ∣₂ (pos 8)
        ∙ cong (pos 8 ℤ[ G ]·_) (cong ∣_∣₂ (∘∙-idˡ u)) ∙ p

      double : (u : S₊∙ 15 →∙ Y) → ∣ middle ∘∙ u ∣₂ ≡ pos 2 ℤ[ G ]· ∣ u ∣₂
      double = StableDegree.scale 3 7 2

    module At (c : Candidate) where
      open A.Extension (Candidate.attaching c) using (t; restrict)
      raised : up 10 K →∙ Y
      raised = up∙ 9 t

      x : fst G
      x = ∣ raised ∘∙ bottom ∣₂

      Goal = T.∥ Σ[ h ∈ (up 10 K →∙ Y) ] ∣ raised ∣₂ ≡ ∣ middle ∘∙ h ∣₂ ∥₁

      abstract
        restriction : x ≡ fst (iterate 5 2 9) ν′
        restriction = cong ∣_∣₂ (sym (up∙-composition 9 t (up∙ 1 Eight.bottom)))
          ∙ sym (Along.computes 5 2 9 (t ∘∙ up∙ 1 Eight.bottom))
          ∙ cong (fst (iterate 5 2 9)) restrict

        order : pos 4 ℤ[ G ]· x ≡ 1π' 15
        order = cong (pos 4 ℤ[ G ]·_) restriction
          ∙ sym (homPresℤ· (iterate 5 2 9) ν′ (pos 4))
          ∙ cong (fst (iterate 5 2 9)) four ∙ IsGroupHom.pres1 (snd (iterate 5 2 9))

        lift-half : (y : fst G) → pos 2 ℤ[ G ]· y ≡ x → pos 8 ℤ[ G ]· y ≡ 1π' 15 → Goal
        lift-half = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → isPropΠ λ _ → T.squash₁))
          λ u q p → T.map (λ { (h , e) → h , E.unique 9 Y (fourth-stem 6) raised (middle ∘∙ h)
            (sym (cong ∣_∣₂ (∘∙-assoc middle h bottom)
              ∙ cong (fst (π'∘∙Hom 14 middle)) e ∙ double u ∙ q)) })
            (E.At.extend 10 Y u (attach u p))

        result : Goal
        result = lift-half (pos 3 ℤ[ G ]· z)
          (sym (multiply G z 2 3) ∙ snd d)
          (sym (multiply G z 8 3) ∙ P.period z)
          where
          d : Σ[ z ∈ fst G ] pos 6 ℤ[ G ]· z ≡ x
          d = P.divide 3 6 refl x order
          z : fst G
          z = fst d

  abstract
    half : (c : Candidate) →
      T.∥ Σ[ h ∈ (up 10 K →∙ S₊∙ 12) ] ∣ up∙ 9 (Candidate.t c) ∣₂ ≡ ∣ middle ∘∙ h ∣₂ ∥₁
    half = At.result

module Ambiguity where
  -- The ambiguity from the low extension factors through S¹⁷, hence
  -- contributes a product of degrees six and three.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Morphisms using (isInKer)
  open import StableStems.Vanishing using (fifth-stem)
  open import LowMooreSource using (K; top; module Eight)
  open import SuspendedCofiber using (up; up∙; up∙-composition; adj; natural; lower-natural; loops)
  open import SuspendedCofiber using (module Factor)
  open import SuspendedClasses using (normalize)
  import SpectrumCharts
  open SpectrumCharts.Products using (image)
  open import SpectrumPairings using (read)
  open import NineSpectrum using (module ν²ν)
  open import NineSpectrumCone using (test; vanishes; six-three)

  private
    Y = S₊∙ 11
    a = adj 11 {K} {Y}
    b = adj 11 {S₊∙ 5} {Y}
    d = adj 11 {S₊∙ 6} {Y}
    module Top = Factor {Y = loops 10 Y} Eight.degree

  abstract
    factor : (f : up 11 K →∙ Y) → T.∥ Σ[ u ∈ (S₊∙ 17 →∙ Y) ] ∣ u ∘∙ up∙ 11 top ∣₂ ≡ ∣ f ∣₂ ∥₁
    factor f = T.map lift-out (Top.through-top (Iso.inv a f) null)
      where
      null : ∣ Iso.inv a f ∘∙ Eight.bottom ∣₂ ≡ ∣ const∙ _ _ ∣₂
      null = sym (cong ∣_∣₂ (lower-natural 11 {S₊∙ 5} {K} {Y} f Eight.bottom))
        ∙ cong (ST.map (Iso.inv b))
          (isContr→isProp (fifth-stem 4) ∣ f ∘∙ up∙ 11 Eight.bottom ∣₂
            ∣ Iso.fun b (const∙ _ _) ∣₂)
        ∙ cong ∣_∣₂ (Iso.ret b _)
      lift-out : (Σ[ h ∈ (S₊∙ 6 →∙ loops 11 Y) ] ∣ h ∘∙ top ∣₂ ≡ ∣ Iso.inv a f ∣₂) →
        Σ[ u ∈ (S₊∙ 17 →∙ Y) ] ∣ u ∘∙ up∙ 11 top ∣₂ ≡ ∣ f ∣₂
      lift-out (h , p) = Iso.fun d h , sym (cong ∣_∣₂ (natural 11 {K} {S₊∙ 6} {Y} h top))
        ∙ cong (ST.map (Iso.fun a)) p ∙ cong ∣_∣₂ (Iso.sec a f)

    six-by-three : (u : S₊∙ 17 →∙ Y) (g : S₊∙ 19 →∙ S₊∙ 16) →
      isInKer test (image 9 0 ∣ u ∘∙ up∙ 1 g ∣₂)
    six-by-three u g =
      cong (λ z → fst test (image 9 0 ∣ u ∘∙ z ∣₂)) (normalize 18 g)
      ∙ cong (fst test) (sym (ν²ν.evaluate x y u g (secEq (fst (read 6 3 3)) ∣ u ∣₂) (secEq (fst (read 3 6 11)) ∣ g ∣₂)))
      ∙ vanishes _ (six-three x y)
      where
      x : fst (SpectrumCharts.G 6 3)
      x = invEq (fst (read 6 3 3)) ∣ u ∣₂
      y : fst (SpectrumCharts.G 3 6)
      y = invEq (fst (read 3 6 11)) ∣ g ∣₂

    ambiguity : (f : up 11 K →∙ Y) (v : S₊∙ 9 →∙ K) →
      isInKer test (image 9 0 ∣ f ∘∙ up∙ 11 v ∣₂)
    ambiguity f v = T.rec (ST.squash₂ _ _) (λ { (u , e) →
      cong (λ z → fst test (image 9 0 (ST.map (_∘∙ up∙ 11 v) z))) (sym e)
      ∙ cong (λ z → fst test (image 9 0 ∣ z ∣₂)) (∘∙-assoc u (up∙ 11 top) (up∙ 11 v)
        ∙ cong (u ∘∙_) (sym (up∙-composition 11 top v)))
      ∙ six-by-three u (up∙ 10 (top ∘∙ v)) }) (factor f)

module Comparison where
  -- Evaluate an extension on the chosen coextension γ. After suspension
  -- and passage to the quotient by products only the restriction matters.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
  open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
  open import LowMooreSource using (K)
  open import SuspendedCofiber using (up; up∙; up∙-composition; adj; natural; lower-natural; loops)
  open SuspendedCofiber.Additivity using (raise; start)
  open import SuspendedCofiber using (module Compare)
  open Ambiguity using (ambiguity)
  open import MuReadout using (W)
  open import NineSpectrumCone using (test)
  open import SpectrumCharts using (from-base; module Products)
  open Products using (image)
  import Puppe

  private
    Y = S₊∙ 11
    Z = loops 8 Y
    module L = Puppe.Loops Z
    stage : GroupHom (L.H (S₊∙ 11)) W
    stage = compGroupHom (start 10 Z) (compGroupHom (raise 9 10 Y)
      (compGroupHom (GroupEquiv→GroupHom (from-base 9 0)) test))

    abstract
      compute : (g : S₊∙ 11 →∙ loops 9 Y) →
        fst stage ∣ g ∣₂ ≡ fst test (image 9 0 ∣ Iso.fun (adj 9 {S₊∙ 11} {Y}) g ∣₂)
      compute g = refl

  module On (t : up 1 K →∙ S₊∙ 3) (v : S₊∙ 9 →∙ K) where
    module C = PointedArrow t
    Q = C.Cofiber
    top = connecting∙ (fst t)
    private
      module E = Compare {Y = Z} t
      module P = L.Sequence t
      a = adj 9 {Q} {Y}
      b = adj 9 {S₊∙ 3} {Y}
      d = adj 9 {up 2 K} {Y}

    module With (γ : S₊∙ 11 →∙ Q) (lift-γ : top ∘∙ γ ≡ up∙ 2 v) where
      private
        h : GroupHom (L.H Q) W
        h = compGroupHom (L.pull γ) stage

        abstract
          killed : (x : fst (L.H (up 2 K))) → isInKer h (fst P.collapse x)
          killed = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
            cong (λ z → fst stage ∣ z ∣₂) (∘∙-assoc u top γ ∙ cong (u ∘∙_) lift-γ)
            ∙ compute (u ∘∙ up∙ 2 v)
            ∙ cong (λ z → fst test (image 9 0 ∣ z ∣₂))
              (natural 9 {S₊∙ 11} {up 2 K} {Y} u (up∙ 2 v))
            ∙ ambiguity (Iso.fun d u) v

          evaluate : (f : up 9 Q →∙ Y) →
            fst h ∣ Iso.inv a f ∣₂ ≡ fst test (image 9 0 ∣ f ∘∙ up∙ 9 γ ∣₂)
          evaluate f = compute (Iso.inv a f ∘∙ γ)
            ∙ cong (λ z → fst test (image 9 0 ∣ z ∣₂)) (natural 9 {S₊∙ 11} {Q} {Y} (Iso.inv a f) γ
              ∙ cong (_∘∙ up∙ 9 γ) (Iso.sec a f))

          restrict : (f : up 9 Q →∙ Y) →
            Iso.inv b (f ∘∙ up∙ 9 C.quotient) ≡ Iso.inv a f ∘∙ C.quotient
          restrict f = lower-natural 9 {S₊∙ 3} {Q} {Y} f C.quotient

      abstract
        compare : (f g : up 9 Q →∙ Y) →
          ∣ f ∘∙ up∙ 9 C.quotient ∣₂ ≡ ∣ g ∘∙ up∙ 9 C.quotient ∣₂ →
          fst test (image 9 0 ∣ f ∘∙ up∙ 9 γ ∣₂) ≡ fst test (image 9 0 ∣ g ∘∙ up∙ 9 γ ∣₂)
        compare f g e = sym (evaluate f)
          ∙ E.same h killed ∣ Iso.inv a f ∣₂ ∣ Iso.inv a g ∣₂
            (sym (cong ∣_∣₂ (restrict f)) ∙ cong (ST.map (Iso.inv b)) e ∙ cong ∣_∣₂ (restrict g))
          ∙ evaluate g

-- The half of the suspended attaching map produces a comparison with
-- the ordinary mod-two Moore space, agreeing on the bottom sphere up to pointed homotopy.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import LowMooreSource using (K)
open import MuClassification using (Candidate; module Candidate)
open import SuspendedEtaChain using (η₃)
open import SuspendedCofiber using (up; up∙; up∙-composition)
open import SuspensionComposition using (module Along)
open import NinthStemCandidate using (left; middle; right; module Bracket)
import HigherStems.TodaCofiber as Toda
open import SpectrumCharts using (module Products)
open Products using (image)
open import NineClassification using (μ)
open import NineSpectrumCone using (test)

module C = Toda.For left middle right
M = C.Middle.Cofiber

private
  i = C.Middle.quotient

  abstract
    eta : ∣ up∙ 8 η₃ ∣₂ ≡ ∣ left ∣₂
    eta = sym (Along.computes 3 2 8 η₃)

module On (c : Candidate) where
  open Candidate c using (t; v; γ; lift-γ; lambda; restrict-lambda; μ₃)
  private
    module A = Comparison.On t v
    module B = A.With γ lift-γ
    module E = SuspendedCofiber.On.At t 9 M
    f : up 9 A.Q →∙ S₊∙ 11
    f = up∙ 8 lambda
    j = up∙ 9 A.C.quotient

    abstract
      null : ∣ i ∘∙ up∙ 9 t ∣₂ ≡ ∣ const∙ _ _ ∣₂
      null = T.rec (ST.squash₂ _ _) (λ { (h , e) →
        cong (ST.map (i ∘∙_)) e ∙ cong ∣_∣₂ (sym (∘∙-assoc i middle h)
          ∙ cong (_∘∙ h) C.Middle.quotient-null
          ∙ constantPointed≡ (const∙ _ _ ∘∙ h) refl) }) (Halving.half c)

      agrees : ∣ f ∘∙ j ∣₂ ≡ ∣ left ∣₂
      agrees = cong ∣_∣₂ (sym (up∙-composition 8 lambda (up∙ 1 A.C.quotient))
        ∙ cong (up∙ 8) restrict-lambda) ∙ eta

      low : μ c ≡ ∣ f ∘∙ up∙ 9 γ ∣₂
      low = Along.computes 11 2 8 μ₃ ∙ cong ∣_∣₂ (up∙-composition 8 lambda (up∙ 1 γ))

  module _ (p : Bracket.LeftNull) where
    private
      g = C.extension p
      Result : Type₀
      Result = Σ[ x ∈ π' 20 M ] fst test (image 9 0 (fst (π'∘∙Hom 19 g) x)) ≡
        fst test (image 9 0 (μ c))

      abstract
        compare : (φ : up 9 A.Q →∙ M) → ∣ φ ∘∙ j ∣₂ ≡ ∣ i ∣₂ → Result
        compare φ e = ∣ φ ∘∙ up∙ 9 γ ∣₂ ,
          cong (λ z → fst test (image 9 0 ∣ z ∣₂)) (sym (∘∙-assoc g φ (up∙ 9 γ)))
          ∙ B.compare (g ∘∙ φ) f (cong ∣_∣₂ (∘∙-assoc g φ j) ∙ cong (ST.map (g ∘∙_)) e
            ∙ cong ∣_∣₂ (C.extension-restrict p) ∙ sym agrees)
          ∙ cong (λ z → fst test (image 9 0 z)) (sym low)

    abstract
      descends : T.∥ Result ∥₁
      descends = T.map (λ { (φ , e) → compare φ e }) (E.extend i null)
