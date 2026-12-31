{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ThirdCubicTwentyThree where

-- The surviving ternary class of π₂₃(S⁵) has trivial double suspension.
-- This kills its projection through the cubic fibre. The comparison
-- through degree 24 then divides the whole image by three.

open import Cubical.Foundations.Prelude

private module ThirdCubicDegree24 where
  -- The mod-three fibre comparison for J₂(S²) through degree 24.
  -- The last column is pure, with unit coefficient 15400 ≡ 1 mod 3.

  open import Cubical.Foundations.Function using (_∘_)

  private module ThirdCubicFourth where
    -- The fourth power of the cubic Hopf invariant pulls back to
    -- 15400 times the twelfth divided power on ΩS³. The same coefficient
    -- appears one column earlier by multiplying with D₂.

    open import Cubical.Foundations.Isomorphism using (isoFunInjective)
    open import Cubical.Data.Int using (ℤ; pos; abs; ·lCancel)
    open import Cubical.Data.Nat using (ℕ; isSetℕ; snotz; module PlusBis)
    open import Cubical.Algebra.Group.Morphisms using (GroupHom)
    open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
    open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
    open import Cubical.Algebra.Group.ZAction using (homPresℤ·; ℤ·≡·)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.James.Base as J
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.GroupStructure
    open import Cubical.ZCohomology.RingStructure.CupProduct
    open import Cubical.ZCohomology.RingStructure.RingLaws using (0ₖ-⌣ₖ; assoc-⌣)
    open import Cubical.ZCohomology.RingStructure.GradedCommutativity using (gradedComm-⌣)
    open import StemSeven.ProjectiveExtension using (L)
    open import StemSeven.WordCoordinates using (D₁; encode; Integral)
    open import StemSeven.MiddleCoordinates using (D₂; D₃)
    open import StemSeven.JamesPowers using (mul; right; left; third)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import EighthDividedPower using (eighth; module Next)
    open import CircleEighteen using (module IntegralShift; module Nine)
    open import CircleEleventhPower using (module Ten; module Eleven; D₁₁; twenty-two)
    open import ThirdCubicInvariant using (James; Agreement)
    open import ThirdCubicProduct using (module W; module On)
    import PrimaryHeight
    import EvenWordPowers
    import JamesWordClasses

    module P = EvenWordPowers.For 4
    module Twelve = Next 19 11 Ten.word Eleven.word (λ _ _ → refl) using (coefficient; word)

    D₁₂ : coHom 24 L
    D₁₂ = IntegralShift.from-word 24 Twelve.word

    module Compare (r : ℕ) where
      module A = EvenWordPowers.For r using (W; d; linear; power; quadratic; u)
      module B = JamesWordClasses.At r using (cubic; linear; quadratic)
      open A using (d)
      open PlusBis using (_+'_)
      n = d +' d
      m = d +' n

      linear : (x : A.W) → A.linear x ≡ B.linear x
      linear J.[] = refl
      linear (x J.∷ w) = cong (A.u x +ₖ_) (linear w)
      linear (J.unit w i) j = lUnitₖ d (linear w j) (~ i)

      quadratic : (x : A.W) → A.quadratic x ≡ B.quadratic x
      quadratic J.[] = refl
      quadratic (x J.∷ w) = cong₂ _+ₖ_ (cong (A.u x ⌣ₖ_) (linear w)) (quadratic w)
      quadratic (J.unit w i) j = (sym (lUnitₖ n (quadratic w j)) ∙ cong (_+ₖ quadratic w j)
        (sym (0ₖ-⌣ₖ d d (linear w j)))) i

      cubic : (x : A.W) → A.power 2 x ≡ B.cubic x
      cubic J.[] = refl
      cubic (x J.∷ w) = cong₂ _+ₖ_ (cong (A.u x ⌣ₖ_) (quadratic w)) (cubic w)
      cubic (J.unit w i) j = (sym (lUnitₖ m (cubic w j)) ∙ cong (_+ₖ cubic w j)
        (sym (0ₖ-⌣ₖ d n (quadratic w j)))) i

    abstract
      even : {A : Type₀} (x y : coHom 6 A) → x ⌣ y ≡ y ⌣ x
      even {A} x y = gradedComm-⌣ 6 6 x y
        ∙ cong (λ p → subst (λ n → coHom n A) p (y ⌣ x))
          (isSetℕ _ _ (PlusBis.+'-comm 6 6) refl) ∙ transportRefl _

      twenty-four : Integral 24 D₁₂
      twenty-four = IntegralShift.next 22 Twelve.word Eleven.word (λ _ _ → refl) twenty-two

      twelve : D₁ ⌣ D₁₁ ≡ mul 12 D₁₂
      twelve = Twelve.coefficient (Eleven.coefficient (Ten.coefficient (Nine.coefficient eighth))) (fst encode)

      fourth : (w : L → P.W) → ST.∣ W.linear ∘ w ∣₂ ⌣ ST.∣ W.cubic ∘ w ∣₂ ≡ mul 4 ST.∣ P.power 3 ∘ w ∣₂
      fourth w = sym (cong₂ _⌣_ (cong ST.∣_∣₂ (funExt λ x → Compare.linear 4 (w x)))
        (cong ST.∣_∣₂ (funExt λ x → Compare.cubic 4 (w x)))) ∙ P.Even.divided even 2 w

    private
      abstract
        cancel : (x y : coHom 24 L) → mul 12 x ≡ mul 12 y → x ≡ y
        cancel x y p = isoFunInjective (fst (fst twenty-four)) x y
          (·lCancel n (fst read x) (fst read y)
            (ℤ·≡· n (fst read x) ∙ sym (homPresℤ· read x n)
            ∙ cong (fst read) p ∙ homPresℤ· read y n
            ∙ sym (ℤ·≡· n (fst read y))) (λ q → snotz (cong abs q)))
          where
          n : ℤ
          n = pos 12
          read : GroupHom (coHomGr 24 L) ℤGroup
          read = GroupIso→GroupHom (fst twenty-four)

        assoc : (y : coHom 18 L) → D₁ ⌣ (D₂ ⌣ y) ≡ (D₁ ⌣ D₂) ⌣ y
        assoc y = assoc-⌣ 2 4 18 D₁ D₂ y
          ∙ cong (λ p → subst (λ n → coHom n L) p ((D₁ ⌣ D₂) ⌣ y))
            (isSetℕ _ _ (sym (PlusBis.+'-assoc 2 4 18)) refl) ∙ transportRefl _

        advance : (k : ℕ) (z : coHom 18 L) (y : coHom 24 L) →
          D₃ ⌣ z ≡ mul 4 y → D₂ ⌣ z ≡ mul k D₁₁ → y ≡ mul k D₁₂
        advance k z y q t = cancel y (mul k D₁₂)
          (multiply (coHomGr 24 L) y 3 4
            ∙ cong (mul 3) (sym q)
            ∙ sym (left 6 18 3 D₃ z)
            ∙ cong (_⌣ z) (sym (third (fst encode)))
            ∙ sym (assoc z) ∙ cong (D₁ ⌣_) t
            ∙ right 2 22 k D₁ D₁₁ ∙ cong (mul k) twelve
            ∙ PrimaryHeight.powers (coHomGr 24 L) D₁₂ k 12)

    module At (h : James) (a : Agreement h) where
      module M = On h a using (E₃; last; six; w)
      E₄ : coHom 24 L
      E₄ = ST.∣ P.power 3 ∘ M.w ∣₂
      abstract
        pull : E₄ ≡ mul 15400 D₁₂
        pull = advance 15400 M.E₃ E₄ (cong (_⌣ M.E₃) (sym M.six) ∙ fourth M.w) M.last

  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (fiber; isEquiv; isPropIsEquiv; compEquiv)
  open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
  open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
  open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as S
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
  open import CohomologyCoordinates using (module With)
  open import JamesLowDimension using (dim-stage₂)
  open import ThirdCubicInvariant using (James; Agreement; pairs)
  open import ThirdCubicExtension using (V; word; dimension)
  open import ThirdCubicFibre using (Over; connected; high)
  open import GeneratedRestriction using (module On)
  open import FibreCohomology using (Acyclic; fibre)
  open import LoopDetection using (Killed)
  import OddJames
  import ThirdCubicSources
  import ThirdCubicColumns
  import ThirdCubicFibre

  open import Cubical.Foundations.Equiv using (invEquiv; secEq)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
  open import CohomologyCoordinates using (Coordinates; transport-coordinates; realize)
  open import StemSeven.TorsionTransfer using (inverse)
  open import StemSeven.WordCoordinates using (encode)
  open import CircleEleventhPower using (module Eleven)
  open import ThirdCubicInvariant using (module Target; Pairs; Normalized)
  open ThirdCubicFourth using (module P; module Twelve; even)
  open import DividedCoordinates using (cup)
  open import WordClasses using (module Step)

  import CoefficientShift as Shift
  import WordColumns

  private
    module Last (A : AbGroup ℓ-zero) where
      module R = ThirdCubicSources.On A using (module At; module N; source)
      module N = R.N
      module Z = R.At 23

      abstract
        trivial : isContr (R.source 23)
        trivial = isOfHLevelRespectEquiv 0
          (compEquiv (_ , Z.P.pure (subst (λ X → isContr S.∥ (V → typ X) ∥₂)
            (sym (With.sphere A 2 21)) (N.away 3 2 2 refl)))
            (_ , Z.Z.first-only (subst (λ X → isContr S.∥ (V → typ X) ∥₂)
            (sym (With.sphere A 4 19)) (N.away 3 0 4 refl))))
          (N.away 3 4 0 refl)

    module W = WordColumns.At 2 even using (module WithCoefficients)

    module Basis (A : AbGroup ℓ-zero) (k : Killed 3 (AbGroup→Group A)) where
      module R = ThirdCubicSources.On A using (module At; module B; module N; Input)
      module B = R.B
      module N = R.N
      module Z = R.At 24

      abstract
        u₂₂ : Coordinates 22 Eleven.word (EM∙ A 22)
        u₂₂ = subst (λ u → Coordinates 22 u (EM∙ A 22))
          (funExt λ x → cong Eleven.word (secEq encode x))
          (transport-coordinates (invEquiv encode) 22 (Eleven.word ∘ fst encode) (EM∙ A 22) B.U₂₂)

        u₂₄ : Coordinates 24 Twelve.word (EM∙ A 24)
        u₂₄ = Step.raise A 1 20 Eleven.word Twelve.word (Shift.On.shift 2 20 A (cup 2 22))
          (Shift.On.shifts 2 20 A (cup 2 22)) (λ f w x → With.At.add A 23 f _ _) u₂₂

        U₂₄ : Coordinates 24 (Twelve.word ∘ fst encode) (EM∙ A 24)
        U₂₄ = transport-coordinates encode 24 Twelve.word (EM∙ A 24) u₂₄

        V₂₄ : Coordinates 24 (P.power 3 ∘ fst Target.encode) (EM∙ A 24)
        V₂₄ = transport-coordinates Target.encode 24 (P.power 3) (EM∙ A 24)
          (W.WithCoefficients.coordinates 3 A k 3)

      input₂₄ : R.Input 24
      input₂₄ = compEquiv (realize 24 (P.power 3 ∘ fst Target.encode) (EM∙ A 24) , V₂₄)
        (compEquiv (_ , Z.P.pure (subst (λ X → isContr S.∥ (V → typ X) ∥₂)
          (sym (With.sphere A 2 22)) (N.away 3 3 1 refl)))
          (_ , Z.Z.first-only (subst (λ X → isContr S.∥ (V → typ X) ∥₂)
          (sym (With.sphere A 4 20)) (N.away 3 1 3 refl))))

    module Comparison (p : Pairs) (q : Normalized p) (h : James) (a : Agreement h)
      (A : AbGroup ℓ-zero) (k : Killed 3 (AbGroup→Group A)) where
      module H = ThirdCubicColumns.On p q h a A k using (module C; module E; through-twenty-two)
      module C = H.C
      open Basis A k

      abstract
        twenty-three : isEquiv (C.column 23)
        twenty-three = isoToIsEquiv (iso (C.column 23) (λ _ → fst (Last.trivial A))
          (λ _ → isContr→isProp (OddJames.On.three A 11) _ _) (snd (Last.trivial A)))

        twenty-four : isEquiv (C.column 24)
        twenty-four = B.by-coefficient 23 15399 3 (C.column 24) (fst input₂₄) (Twelve.word ∘ fst encode)
          k (inverse 3 15400 1 5133 refl) (snd input₂₄) U₂₄ λ f →
          cong S.∣_∣₂ (funExt (H.E.At.constant 24 (fst f ∘ P.power 3 ∘ fst Target.encode)))
            ∙ cong (S.map (fst f ∘_)) (ThirdCubicFourth.At.pull h a)

        through : C.Below 24
        through = (H.through-twenty-two , twenty-three) , twenty-four

  module At (h : James) (a : Agreement h) (s : Over h) where
    module J = ThirdCubicFibre.At h a s using (module F; i; simple)

    abstract
      full : (v : typ J.F.fib) (A : AbGroup ℓ-zero) → Killed 3 (AbGroup→Group A) →
        Acyclic (fiber J.i v) A 22
      full v A k = T.rec (isPropIsEquiv _) (λ { (p , q) →
        fibre J.i J.simple A 22 (isEquiv→isEmbedding
          (On.restriction (word p) (fst h) refl J.i (isConnectedSubtr 6 1 high) connected
            dim-stage₂ dimension A 20 (Comparison.through p q h a A k))) v }) pairs

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π'; π'-comm)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupIso→GroupEquiv; invGroupIso)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import PrimaryVanishing using (Free)
open import PrimaryHeight using (cancel)
open import ThreeByThree using (send; Period)
open import RelativeMultiple using (Divisible; Killed)
open import PeriodCharts using (along)
open import ThirdCubicBridge using (Model; models; module ModelAt)
open import ThirdCubicInvariant using (James; Agreement)
open import ThirdCubicLifting using (module A; module B; V)
open import PrimitiveDegree using (Primitive)

import ThirdCubicFibre as C

import PrimeCofibreTransfer
import PrimaryVanishing
import JamesImageDivision

import PrimitiveSphereLift
import ModuloImage
import ScalarDivision
open IsGroupHom

Low = π'Gr 21 (S₊∙ 5)
High = π'Gr 22 (S₊∙ 5)
Top = π'Gr 23 (S₊∙ 7)
G = π'Gr 23 (S₊∙ 3)
R = π'Gr 4 (Ω (S₊∙ 3))
comm = π'-comm 22 {A = S₊∙ 3}
read = A.up 22
private module D = ScalarDivision.At G comm 3

module At (low : Killed 4 Low) (high : Killed 24 High) (top : Killed 2 Top)
    (g : S₊∙ 5 →∙ Ω (S₊∙ 3)) (prim : Primitive R ∣ g ∣₂)
    (zero : (x : fst High) → Period 3 High x → isInKer (compGroupHom (π'∘∙Hom 22 g) read) x)
    (h : James) (a : Agreement h) where
  module F = π'LES h
  f = compGroupHom (π'∘∙Hom 22 g) read

  abstract
    divide : (x : fst High) → D.Has (fst f x)
    divide x = D.drop 8 2 5 refl _ T.∣ 1π' 24 , pres1 (snd D.P)
      ∙ sym (sym (homPresℤ· f x (pos 8)) ∙ zero _ (sym (multiply High x 3 8) ∙ high x)) ∣₁

  private
    module On (m : Model) (s : C.Over h) where
      module M = ModelAt m
        using (module Into; X; Y; compare; connected-q; first; onto; proj; q; right)
      module K = C.At h a s using (covers; i; simple)
      module Reflect = PrimeCofibreTransfer.On.Back 3 18 M.q
        (isConnectedSubtr 3 3 (sphereConnected 5)) M.connected-q M.compare 8
        (inverse 3 8 2 5 refl) high

      abstract
        free : Free 3 (π'Gr 21 M.Y)
        free = PrimaryVanishing.At.along 3 (π'∘∙Hom 21 M.proj) (M.first 18)
          (λ x t → Reflect.reflect x t (cancel {Low} 3 4 (inverse 3 4 1 1 refl) _
            (send {n = 3} (π'∘∙Hom 21 M.q) x t) (low _)))

      module With (t : K.i (pt M.Y) ≡ pt F.fib) where
        module Ch = M.Into.Chosen h a s t using (module K; cover; k)
        module Q = Ch.K
        module Image = JamesImageDivision.At.Via 18 3 h Q.j comm read using (divide)
        b = compGroupHom (π'∘∙Hom 4 Ch.k) (F.fib→A 4)
        r = compGroupHom (π'∘∙Hom 22 Ch.k) (compGroupHom (F.fib→A 22) read)
        r' = compGroupHom (π'∘∙Hom 22 Q.j) (compGroupHom (F.fib→A 22) read)

        module Given (u : S₊∙ 5 →∙ M.X) (eq : fst b ∣ u ∣₂ ≡ ∣ g ∣₂) where
          module N = PrimitiveSphereLift.At.In M.q Ch.k (fst , refl) (M.right 1) g prim u eq 19
            using (Q; agrees; b; divide)
          abstract
            initial : (x : π' 23 M.X) → D.Has (fst r x)
            initial = ModuloImage.At.Split.divide 3 comm N.b N.Q (M.right 19) N.divide r
              8 2 5 refl high (λ z → subst D.Has (cong (fst read) (sym (N.agrees z))) (divide z))

        abstract
          initial : (x : π' 23 M.X) → D.Has (fst r x)
          initial x = T.rec T.squash₁ (λ { (v , t) → choose v t }) (Ch.cover ∣ g ∣₂)
            where
            choose : (v : π' 5 M.X) → fst b v ≡ ∣ g ∣₂ → D.Has (fst r x)
            choose = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ u eq → Given.initial u eq x

          stage : (x : π' 23 M.Y) → D.Has (fst r' x)
          stage x = T.rec T.squash₁ (λ { (v , p) →
            subst D.Has (assoc v ∙ cong (fst r') p) (initial v) }) (M.onto 19 x)
            where
            assoc : (v : π' 23 M.X) → fst r v ≡ fst r' (fst (π'∘∙Hom 22 M.proj) v)
            assoc = S.elim (λ _ → S.isSetPathImplicit) λ u →
              cong (fst (compGroupHom (F.fib→A 22) read)) (cong S.∣_∣₂ (∘∙-assoc Q.j M.proj u))

          source : (v : π' 23 V) → D.Has (fst read v)
          source = Image.divide (isConnectedSubtr 4 1 (K.covers (pt F.fib)))
            (ThirdCubicDegree24.At.full h a s (pt F.fib)) (λ x t _ → free x t) 2 2 1 refl
            (along 2 (GroupIso→GroupEquiv (invGroupIso (B.adj 22))) top) stage

      abstract
        source : (v : π' 23 V) → D.Has (fst read v)
        source v = Tr.rec T.squash₁ (λ t → With.source t v)
          (fst (isConnectedPath 1 (isConnectedSubtr 2 1 K.simple) (K.i (pt M.Y)) (pt F.fib)))

  abstract
    result : Divisible 3 G
    result x = T.rec2 T.squash₁ (λ m s → subst D.Has (Iso.sec (fst (A.adj 22)) x)
      (On.source m s (fst (A.down 22) x))) models (C.section h)
