{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenSevenEightMarked where

-- Explicit charts in stem eighteen on S⁷ and S⁸. The ternary
-- axis comes from a normalized relative James class. The four
-- coordinates on S⁸ follow by the octonionic splitting.

open import Cubical.Foundations.Prelude

private module EighteenSevenEight where
  -- Assemble π₂₅(S⁷) from the marked binary pair and the single
  -- ternary line. The octonionic product adds the eleventh stem to
  -- obtain π₂₆(S⁸).
  open import Cubical.Data.Nat using (ℕ; suc; _·_)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
  open import Cubical.Algebra.Group.MorphismProperties using (GroupEquivDirProd; compGroupEquiv)
  open import ChosenCharts using (C; _⊕_)
  open import ThreeByThree using (Period)
  open import EighteenEightBound using (A₇; A₈; c₇)
  open import EighteenOctonionicCharts using (module Seven)
  open import EighteenFifthWitness using (module Axes)
  open import OctonionicSplitting using (splitting)
  open import OddSphereFiniteness using (module Odd)
  import OddTorsionTest
  import EighteenSevenExponent
  import EighteenFifthDouble
  import EighteenSeventhAtThree
  import EighteenAway
  import EighteenFive
  import ExponentTwentyFour

  SevenModel = (C 8 ⊕ C 2) ⊕ C 3
  EightModel = C 504 ⊕ SevenModel
  module A = ExponentTwentyFour.At c₇ EighteenSevenExponent.exponent

  abstract
    odd : (r : ℕ) (x : fst A₇) → Period (suc (2 · r)) A₇ x → Period 3 A₇ x
    odd = OddTorsionTest.At.three A₇ EighteenAway.At.seven EighteenSeventhAtThree.reduced EighteenFive.seven

    exponent : (x : fst A₇) → Period 24 A₇ x
    exponent = A.full (Odd.bounded 2 17) odd

    twenty-five-seven : T.∥ GroupEquiv SevenModel A₇ ∥₁
    twenty-five-seven = T.map (λ t → A.chart Seven.chart t exponent) EighteenFifthDouble.chart

    twenty-six-eight : T.∥ GroupEquiv EightModel A₈ ∥₁
    twenty-six-eight = T.map (λ e → compGroupEquiv
      (GroupEquivDirProd (Axes.eleven 2) e) (splitting 24)) twenty-five-seven

private module MarkedEightTwoThree where
  -- Combine the marked 8-, 2- and 3-torsion axes by the
  -- canonical addition map, retaining all three generator formulas.

  open import Cubical.Data.Fin.Base using (fone; fzero)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom)
  open import StemSeven.TorsionTransfer using (Comm; module Torsion)
  open import ChosenCharts using (C; _⊕_)
  open import ThreeByThree using (Period)
  open import BinarySaturation using (Part)
  import ExponentTwentyFour

  Model = (C 8 ⊕ C 2) ⊕ C 3

  module At {G : Group₀} (c : Comm G) (eight : (v : Part G) → Period 8 G (fst v))
    (all : (x : fst G) → Period 24 G x)
    (b : GroupEquiv (C 8 ⊕ C 2) (Torsion.group G c 8))
    (t : GroupEquiv (C 3) (Torsion.group G c 3)) where
    private
      module A = ExponentTwentyFour.At c eight
      module V = GroupStr (snd G)
    chart : GroupEquiv Model G
    chart = A.chart b t all

    abstract
      binary : (v : fst (C 8 ⊕ C 2)) → fst (fst chart) (v , fzero) ≡ fst (fst (fst b) v)
      binary v = cong (fst (fst (fst b) v) V.·_) (cong fst (IsGroupHom.pres1 (snd t))) ∙ V.·IdR _

      ternary : (w : fst (C 3)) → fst (fst chart) ((fzero , fzero) , w) ≡ fst (fst (fst t) w)
      ternary w = cong (V._· fst (fst (fst t) w)) (cong fst (IsGroupHom.pres1 (snd b))) ∙ V.·IdL _

private module SeventhRimSelection where
  -- The normalized rim applied to 80σ determines a lift up to a
  -- bottom class. After multiplying by 32 the only ambiguity is a
  -- double suspension from the ternary line of S⁵, which is zero.

  open import Cubical.Foundations.Pointed
  open import Cubical.HITs.Sn using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T

  private module SeventhNormalizedAxis where
    -- The James-counit normalization specifies a unique homotopy class
    -- of axes. Any other axis factors through it on homotopy classes,
    -- so the established covering property passes to the normalized one.

    open import Cubical.Foundations.Equiv using (equivToIso)
    open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
    open import Cubical.Foundations.HLevels
    open import Cubical.HITs.Susp using (suspFun∙)
    open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
    open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
    open import HopfKernel.AttachmentKernel using (post-surjective)
    open import SuspendedClasses using (step; normalize; pointed)
    open import SixthRimSection using (module R; F; j; q; Marked; module Given)
    open import SphereImageCover using (Covered; Covers)

    Sphere = S₊∙ 16
    Axis = Sphere →∙ F
    Normal : Axis → Type₀
    Normal g = Marked (j ∘∙ g)
    Cover : Axis → Type₀
    Cover = Covers {X = F} {d = 15} 22 32

    private
      abstract
        read : (u v : Sphere →∙ R.Q) → Marked u → Marked v → ∣ u ∣₂ ≡ ∣ v ∣₂
        read u v p t = isoFunInjective (equivToIso (fst (step R.Q 15 15 R.connected (14 , refl)))) _ _
          (cong ∣_∣₂ (sym (normalize 15 u))
            ∙ pointed (isConnectedSubtr 3 15 (isConnectedSusp 17 R.connected))
                (suspFun∙ (fst u)) (suspFun∙ (fst v)) (p ∙ sym t)
            ∙ cong ∣_∣₂ (normalize 15 v))

        along : (g v : Axis) (u : Sphere →∙ Sphere) →
          ∣ g ∘∙ u ∣₂ ≡ ∣ v ∣₂ → Cover v → Cover g
        along g v u p c z = T.map (λ { (w , t) → fst (π'∘∙Hom 22 u) w , compose w ∙ t }) (c z)
          where
          compose : (x : π' 23 Sphere) →
            fst (π'∘∙Hom 22 g) (fst (π'∘∙Hom 22 u) x) ≡ fst (π'∘∙Hom 22 v) x
          compose = S.elim (λ _ → S.isSetPathImplicit) λ f → cong ∣_∣₂ (sym (∘∙-assoc g u f))
            ∙ cong (S.map (_∘∙ f)) p

    module At (low : isContr (π' 15 (S₊∙ 11))) (high : isContr (π' 16 (S₊∙ 11))) where
      module J = Given low high

      abstract
        unique : (g v : Axis) → Normal g → Normal v → ∣ g ∣₂ ≡ ∣ v ∣₂
        unique g v p r = isInjective→isMono q J.mono (read (j ∘∙ g) (j ∘∙ v) p r)

        cover : Covered 22 15 32 F → (g : Axis) → Normal g → Cover g
        cover known g p = T.rec (isPropΠ λ _ → T.squash₁) (λ { (v , t) → T.rec
          (isPropΠ λ _ → T.squash₁) (λ { (w , h) → descend v t w h })
          (post-surjective 15 (j ∘∙ g)
            (isConnectedFunSubtr 17 4 _ (J.accurate (j ∘∙ g) p)) ∣ j ∘∙ v ∣₂) }) known
          where
          descend : (v : Axis) → Cover v → (w : π' 16 Sphere) →
            fst (π'∘∙Hom 15 (j ∘∙ g)) w ≡ ∣ j ∘∙ v ∣₂ → Cover g
          descend v t = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → isPropΠ λ _ → T.squash₁))
            λ u e → along g v u (isInjective→isMono q J.mono
              (cong ∣_∣₂ (sym (∘∙-assoc j g u)) ∙ e)) t

  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  open import Cubical.Foundations.HLevels using (isPropΠ)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import ChosenCharts using (C)
  open import ThreeByThree using (Period)
  open import RelativeMultiple using (Killed)
  open import SphereImageCover using (Covered)
  open import SixthStageBottom using (Span; X; Z)
  open import SixthRimSection using (F)
  open import SixthRimReadout using (K)
  import SixthRimReadout
  open SeventhNormalizedAxis using (Normal; Axis; Cover)
  open import SeventhRimObstruction using (r; E₆; i; G)
  open import SeventhRimExtension using (c; f; E²; Generated)
  open import SeventhRimChart using (Choice; module Primary; module With)
  import TorsionLifts
  import CyclicSecondaryImage
  import SeventhRimExtension as Rim
  module Axis = SeventhNormalizedAxis

  module Given
    (low : isContr (π' 15 (S₊∙ 11))) (high : isContr (π' 16 (S₊∙ 11)))
    (known : Covered 22 15 32 F)
    (δ : GroupHom Z SixthRimReadout.F) (exact : (x : fst Z) → isInKer δ x → isInIm i x)
    (bottom : Span) (small : Killed 24 X) (e : GroupEquiv (C 240) K)
    (lifts : (x : fst G) → Period 27 G x → TorsionLifts.Lift 81 r x)
    (kills : (x : fst X) → Period 3 X x → isInKer E² x) where
    module A = Axis.At low high
    module E = Rim.Given δ exact bottom small e lifts
    open E public using (σ; α)
    Boundary : Axis → fst Z → Type₀
    Boundary v x = fst δ x ≡ fst (π'∘∙Hom 22 v) α
    section : fst Z → fst G
    section x = pos 32 ℤ[ G ]· fst r x
    Witness = Σ[ v ∈ Axis ] Normal v × (Σ[ x ∈ fst Z ] Boundary v x)
    read : Witness → fst G
    read (_ , _ , x , _) = section x

    private
      module H = GroupStr (snd G)
      abstract
        from-five : (y : fst G) → isInIm f y → y ≡ H.1g
        from-five y = T.rec (H.is-set _ _) λ { (v , t) → sym t ∙ kills (fst v) (snd v) }

        zero : (x : fst Z) → isInKer δ x → Period 32 G (fst r x)
        zero x p = from-five _ (E.zero x p)

      module Compare = CyclicSecondaryImage.At {V = K} c δ r 32 zero

    abstract
      same : (p q : Witness) → read p ≡ read q
      same (v , p , x , u) (w , q , y , t) = Compare.compare x y
        (u ∙ T.rec (S.squash₂ _ _) (λ z → cong (λ j → fst (π'∘∙Hom 22 j) α) z)
          (Iso.fun S.PathIdTrunc₀Iso (A.unique v w p q)) ∙ sym t)

    module Select
      (exists : (v : Axis) → T.∥ Σ[ x ∈ fst Z ] Boundary v x ∥₁)
      (apart : (v : Axis) → Cover v → (x : fst Z) → Boundary v x → ¬ isInIm E₆ (section x)) where
      private
        raw : T.∥ Witness ∥₁
        raw = T.rec T.squash₁ (λ { (v , p) → T.map (λ x → v , p , x) (exists v) }) A.J.marked

      value : fst G
      value = T.rec→Set H.is-set read same raw

      abstract
        represents : T.∥ Σ[ w ∈ Witness ] read w ≡ value ∥₁
        represents = T.map (λ w → w , cong (T.rec→Set H.is-set read same)
          (T.squash₁ T.∣ w ∣₁ raw)) raw

        separate : ¬ isInIm E₆ value
        separate t = T.rec Empty.isProp⊥ (λ { ((v , p , x , u) , h) →
          apart v (A.cover known v p) x u (subst (isInIm E₆) (sym h) t) }) represents

        nonzero : ¬ (value ≡ 1π' 25)
        nonzero p = separate T.∣ 1π' 24 , IsGroupHom.pres1 (snd E₆) ∙ sym p ∣₁

        period : Period 3 G value
        period = T.rec (H.is-set _ _) (λ { ((v , p , x , u) , h) →
          subst (Period 3 G) h (from-five _ (E.At.triple v (A.cover known v p) x u)) }) represents

        cover : Generated value
        cover = T.rec (isPropΠ λ _ →
          isPropΠ λ _ → T.squash₁) (λ { ((v , p , x , u) , h) →
          subst Generated h (E.At.generates v (A.cover known v p) x u) }) represents

      choice : Choice
      choice = record { a = value ; order = period ; separate = separate ; cover = cover }

      chart : GroupEquiv (C 3) Primary.group
      chart = With.line choice (λ v → kills (fst v) (snd v))

      at-one : fst (fst (fst chart) (1 , tt)) ≡ value
      at-one = H.·IdR value

open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; ·π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquivDirProd; compGroupEquiv)
open import UnstableClient using (fourth-stem; fifth-stem)
open import MarkedSeventh using (seventh-stem)
open import ChosenCharts using (C)
open import BS3OctonionicProjection using (projection)
open import OctonionicSplitting using (splitting; formula)
open import SixthStageGenerator using (δ; module Δ)
open import EighteenSeventhAxes using (axis; bottom)
open import EighteenEightBound using (A₇; A₈; c₇)
open import EighteenOctonionicCharts using (module Seven)
open import EighteenFifthWitness using (module Axes)
open EighteenSevenEight using (SevenModel; EightModel; exponent)
import EighteenSeventhDescent as D
import EighteenSeventhRim as R
import EighteenFiveSixIntegral
import EighteenFifthAtThree
import EighteenFifthDouble
import EighteenSevenExponent
import EighteenOctonion
import EighteenSevenEta

open IsGroupHom

module Rim = SeventhRimSelection.Given (fourth-stem 5) (fifth-stem 4) axis δ Δ.exact
  bottom (EighteenFiveSixIntegral.Given.five EighteenFifthAtThree.reduced)
  (seventh-stem 7) R.lift EighteenFifthDouble.kills

module Ternary = Rim.Select (λ v → D.lifts v D.σ)
  (λ v t x p → R.separate (v , t , x , p))
module All = MarkedEightTwoThree.At c₇ EighteenSevenExponent.exponent exponent Seven.chart Ternary.chart

twenty-five-seven : GroupEquiv SevenModel A₇
twenty-five-seven = All.chart

twenty-six-eight : GroupEquiv EightModel A₈
twenty-six-eight = compGroupEquiv (GroupEquivDirProd (Axes.eleven 2) twenty-five-seven) (splitting 24)

private
  u = fst (fst twenty-five-seven)
  v = fst (fst twenty-six-eight)
  z = fst (fst (Axes.eleven 2))
  p = π'∘∙Hom 25 projection
  E = suspMapπ'Hom {A = S₊∙ 7} 24
  module U = GroupStr (snd A₈)

abstract
  first : u ((fone , fzero) , fzero) ≡ EighteenOctonion.generator
  first = All.binary (fone , fzero) ∙ Seven.first

  second : u ((fzero , fone) , fzero) ≡ EighteenSevenEta.y
  second = All.binary (fzero , fone) ∙ Seven.second

  third : u ((fzero , fzero) , fone) ≡ Ternary.value
  third = All.ternary fone ∙ Ternary.at-one

  coordinates : (a : fst (C 504)) (b : fst SevenModel) →
    v (a , b) ≡ ·π' 25 (fst p (z a)) (fst E (u b))
  coordinates a b = formula 24 (z a) (u b)

  octonionic : (a : fst (C 504)) → v (a , ((fzero , fzero) , fzero)) ≡ fst p (z a)
  octonionic a = coordinates a ((fzero , fzero) , fzero)
    ∙ cong (fst p (z a) U.·_) (cong (fst E) (pres1 (snd twenty-five-seven)) ∙ pres1 (snd E))
    ∙ U.·IdR _

  suspended : (b : fst SevenModel) → v (fzero , b) ≡ fst E (u b)
  suspended b = coordinates fzero b
    ∙ cong (U._· fst E (u b)) (cong (fst p) (pres1 (snd (Axes.eleven 2))) ∙ pres1 (snd p))
    ∙ U.·IdL _
