{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenSixNormalization where

-- Normalize any specified bracket member by translating it inside
-- the Whitehead line. The search for a suitable shift only requires
-- equality of residues modulo sixteen.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms

private module NineteenSixCoset where
  -- The suspension on S⁷ is canonical. Every translation by d(C₁₆)
  -- occurs in the bracket, and any two normalized halves differ by
  -- zero or the central involution.
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Data.Sum.Properties using (isProp⊎)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import NineteenSixTodaOrder using (order)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.MorphismProperties using (idGroupEquiv)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import ThreeByThree using (send; Period)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import StemSeven.Cyclic120 using (module Chart)
  open import HopfLiftDesuspension using (suspend-composite-at)
  open import ChosenCharts using (C)
  open import LowProducts using (ν; η)
  open import SixthTrace using (module W)
  open import SixteenSixDouble using (module Section)
  open import SevenSplit using (module Half)
  open import NineteenSquareLine using (first; mark)
  open import NineteenSixExact using (A₆; c₆)
  open import NineteenLowUpper using (A₇)
  open import NineteenSixSaturation using (d; i; cover)
  open import NineteenSixBound using (E₆; attach)
  open import NineteenSixMidpoint using (axis; two; off; module Given)
  open import NineteenSixToda using (h; suspended; exists; module Bracket)
  open import NineteenSixTodaHalf using (Normalized; half; w)
  import NineteenSixKernel as K
  import TodaCoset
  open S using (∣_∣₂)
  open IsGroupHom

  module X = GroupStr (snd A₆)
  module Y = GroupStr (snd A₇)
  private
    module A = TodaCoset.For (ν 1) (η 6) h
    module V = Chart 15 (C 16) idGroupEquiv
    module M = Half 15 8 refl (C 16) idGroupEquiv
    centre = pos 8 ℤ[ C 16 ]· V.generator
    abstract
      reads : fst d V.generator ≡ w
      reads = cong (fst attach) mark
      central : fst d centre ≡ axis
      central = homPresℤ· d V.generator (pos 8) ∙ cong (pos 8 ℤ[ A₆ ]·_) reads
      product : fst A.pre W.square ≡ w
      product = cong (fst attach) suspended
      before : (x : fst A.L) → isInKer E₆ (fst A.pre x)
      before = S.elim (λ _ → S.isSetPathImplicit) λ u →
        cong ∣_∣₂ (suspend-composite-at 10 24 u (suspMap 23 h))
          ∙ cong (S.map (_∘∙ suspMap 24 (suspMap 23 h))) (Section.zero u)
          ∙ cong ∣_∣₂ (constantPointed≡ _ refl)
      after : (x : fst A.R) → isInKer E₆ (fst A.post x)
      after x = T.rec (S.squash₂ _ _) (Sum.rec (λ p → cong (fst E₆) p ∙ pres1 (snd E₆))
        (λ p → cong (fst E₆) p ∙ off)) (K.all x)
    module Read = A.Read E₆ before after

  value : fst A₇
  value = Read.value exists
  abstract
    suspends : (x : fst A₆) → Bracket.Member x → fst E₆ x ≡ value
    suspends x m = sym (Read.computes exists (x , m))

    period : Period 2 A₇ value
    period = T.rec (S.squash₂ _ _) (λ { (x , m , p) →
      cong (pos 2 ℤ[ A₇ ]·_) (sym (suspends x m)) ∙ sym (homPresℤ· E₆ x (pos 2))
        ∙ cong (fst E₆) (p ∙ sym product) ∙ before W.square }) half

    translate : (x : fst A₆) → Bracket.Member x → (j : fst (C 16)) → Bracket.Member (fst d j X.· x)
    translate x m j = subst Bracket.Member
      (cong₂ X._·_ (homPresℤ· A.pre W.square (pos (fst j))
        ∙ cong (pos (fst j) ℤ[ A₆ ]·_) (product ∙ sym reads)
        ∙ sym (homPresℤ· d V.generator (pos (fst j))) ∙ cong (fst d) (V.generates j))
        (cong (x X.·_) (pres1 (snd A.post)) ∙ X.·IdR _))
      (A.translate (x , m) (pos (fst j) ℤ[ A.L ]· W.square) (1π' 25))

    flip : (x : fst A₆) → Normalized x → Normalized (axis X.· x)
    flip x (m , p) = subst Bracket.Member (cong (X._· x) central) (translate x m centre) ,
      pres· (snd (Torsion.scale A₆ c₆ 2)) axis x ∙ cong₂ X._·_ two p ∙ X.·IdL _

  private
    module T₂ = Torsion A₆ c₆ 2
    module T₃₂ = Torsion A₆ c₆ 32
    module K₆ = GroupTheory A₆
    abstract
      diff : (x y : fst A₆) → fst E₆ x ≡ fst E₆ y → isInKer E₆ (x X.· X.inv y)
      diff x y p = pres· (snd E₆) x (X.inv y) ∙ cong₂ Y._·_ p (presinv (snd E₆) y) ∙ Y.·InvR _
      join : (x y : fst A₆) → (x X.· X.inv y) X.· y ≡ x
      join x y = sym (X.·Assoc _ _ _) ∙ cong (x X.·_) (X.·InvL y) ∙ X.·IdR _

  module With (mono : isInjective d) where
    abstract
      last : (x : fst A₆) → Period 2 A₆ x → isInKer E₆ x → (x ≡ X.1g) ⊎ (x ≡ axis)
      last x p e = T.rec (isProp⊎ (X.is-set _ _) (X.is-set _ _)
        (λ a b → Given.nonzero mono (sym b ∙ a)))
        (λ { (v , t) → Sum.map (λ q → sym t ∙ cong (fst d) q ∙ pres1 (snd d))
           (λ q → sym t ∙ cong (fst d) q ∙ central)
           (M.values v (mono _ (homPresℤ· d v (pos 2) ∙ cong (pos 2 ℤ[ A₆ ]·_) t ∙ p))) })
        (cover 1 x p e)

      compare : (x y : fst A₆) → Normalized x → Normalized y →
        (x ≡ y) ⊎ (x ≡ axis X.· y)
      compare x y (m , p) (n , q) = Sum.map (λ r → sym (join x y) ∙ cong (X._· y) r ∙ X.·IdL _)
        (λ r → sym (join x y) ∙ cong (X._· y) r)
        (last (x X.· X.inv y) (pres· (snd T₂.scale) x (X.inv y)
          ∙ cong₂ X._·_ (p ∙ sym q) (presinv (snd T₂.scale) y) ∙ X.·InvR _)
          (diff x y (suspends x m ∙ sym (suspends y n))))

      member : (x : fst A₆) → Period 32 A₆ x → fst E₆ x ≡ value → Bracket.Member x
      member x p e = T.rec T.squash₁ (λ { (y , m) → T.rec T.squash₁ (λ { (v , t) →
        subst Bracket.Member (cong (X._· y) t ∙ join x y) (translate y m v) })
        (cover 5 (x X.· X.inv y) (pres· (snd T₃₂.scale) x (X.inv y)
          ∙ cong₂ X._·_ (p ∙ sym (fst (order mono y m))) (presinv (snd T₃₂.scale) y) ∙ X.·InvR _)
          (diff x y (e ∙ sym (suspends y m)))) }) exists

private module FiniteLineRetraction where
  -- A finite parametrization can supply an actual lift inside a
  -- subobject of an arbitrary group. Equality is tested in the small
  -- parameter group alone.
  open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
  open import Cubical.Data.Nat.Base using (ℕ)
  open import Cubical.Data.Fin.Base using (Fin; any?)
  open import Cubical.Data.Fin.Properties using (discreteFin)
  open import Cubical.Relation.Nullary using (Dec→Stable)
  open import Cubical.Data.Empty using (isProp⊥)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)

  module At {n : ℕ} {G H : Group₀} (e : Fin n ≃ fst H) (d : GroupHom H G)
      (mono : isInjective d) (t : fst H → fst H) where
    private
      module A = GroupStr (snd G)
      module B = GroupStr (snd H)
      Q : fst H → fst G
      Q = λ i → fst d (t i)
      label = invEq e
      abstract
        obtain : (u : fst H) → T.∥ Σ[ v ∈ fst H ] t v ≡ u ∥₁ → Σ[ y ∈ fst H ] t y ≡ u
        obtain u p = let P = λ i → label (t (fst e i)) ≡ label u
                         i , r = Dec→Stable (any? {n = n} {P = P}
                           (λ j → discreteFin {n} (label (t (fst e j))) (label u)))
                           (λ a → T.rec isProp⊥ (λ { (v , q) →
                             a (label v , cong label (cong t (secEq e v) ∙ q)) }) p)
          in fst e i , sym (secEq e (t (fst e i))) ∙ cong (fst e) r ∙ secEq e u

    module Over (x : fst G) (p : T.∥ Σ[ v ∈ fst H ] Q v ≡ x ∥₁) where
      private
        abstract
          same : (a b : Σ[ y ∈ fst H ] Q y ≡ x) → t (fst a) ≡ t (fst b)
          same (u , q) (v , r) = isInjective→isMono d mono {x = t u} {y = t v} (q ∙ sym r)
        component = T.rec→Set B.is-set (λ a → t (fst a)) same
        u = component p
        abstract
          reads : fst d u ≡ x
          reads = T.rec (A.is-set _ _) (λ a →
            cong (fst d) (cong component (T.squash₁ p T.∣ a ∣₁)) ∙ snd a) p
          member : T.∥ Σ[ v ∈ fst H ] t v ≡ u ∥₁
          member = T.map (λ a → fst a , cong component (T.squash₁ T.∣ a ∣₁ p)) p

      chosen : Σ[ y ∈ fst H ] Q y ≡ x
      chosen = fst (obtain u member) , cong (fst d) (snd (obtain u member)) ∙ reads

open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ChosenCharts using (C)
open import ThreeByThree using (Period)
open import StemSeven.TorsionTransfer using (module Torsion)
open import NineteenSixExact using (A₆; c₆)
open import NineteenSixSaturation using (d; cover)
open import NineteenSixBound using (E₆)
open import NineteenSixOrder using (Long)
open import NineteenSixToda using (module Bracket)
open import NineteenSixTodaOrder using (order)
open import NineteenSixTodaHalf using (w; Normalized; half)
open NineteenSixCoset using (suspends; translate; module X; module Y)

open IsGroupHom

module At (mono : isInjective d) (x : fst A₆) (m : Bracket.Member x) where
  private
    module T₂ = Torsion A₆ c₆ 2
    module T₃₂ = Torsion A₆ c₆ 32
    u = w X.· X.inv (fst T₂.scale x)
    double : fst (C 16) → fst (C 16)
    double v = pos 2 ℤ[ C 16 ]· v

    abstract
      shift : T.∥ Σ[ v ∈ fst (C 16) ] fst d (double v) ≡ u ∥₁
      shift = T.rec T.squash₁ (λ { (y , n , p) →
        T.map (λ { (v , q) → v , homPresℤ· d v (pos 2)
          ∙ cong (fst T₂.scale) q ∙ pres· (snd T₂.scale) y (X.inv x)
          ∙ cong₂ X._·_ p (presinv (snd T₂.scale) x) })
          (cover 5 (y X.· X.inv x)
            (pres· (snd T₃₂.scale) y (X.inv x)
              ∙ cong₂ X._·_ (fst (order mono y n) ∙ sym (fst (order mono x m)))
                (presinv (snd T₃₂.scale) x) ∙ X.·InvR _)
            (pres· (snd E₆) y (X.inv x)
              ∙ cong₂ Y._·_ (suspends y n ∙ sym (suspends x m)) (presinv (snd E₆) x)
              ∙ Y.·InvR _)) }) half
    module R = FiniteLineRetraction.At.Over {n = 16} (idEquiv _) d mono double u shift
    j = fst R.chosen

  generator : fst A₆
  generator = fst d j X.· x

  abstract
    marked : Normalized generator
    marked = translate x m j , pres· (snd T₂.scale) (fst d j) x
      ∙ cong (X._· fst T₂.scale x) (sym (homPresℤ· d j (pos 2)) ∙ snd R.chosen)
      ∙ sym (X.·Assoc _ _ _) ∙ cong (w X.·_) (X.·InvL _) ∙ X.·IdR _

    long : Long generator
    long = order mono generator (fst marked)
