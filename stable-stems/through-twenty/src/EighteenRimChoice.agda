{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenRimChoice where

-- Lift the chosen W₁₉ from S¹⁷ to S¹⁶, then select a correction
-- among the 24 Whitehead multiples giving James invariant ν.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T

private module JointHopfLifting where
  -- For a simultaneous suspension and Hopf comparison, there are two
  -- different choice problems. A finite list for ker E gives an actual
  -- correction of H. A joint kernel killed by 2 lets a uniquely
  -- 2-divisible summand lift with zero Hopf invariant.
  open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
  import Cubical.Foundations.HLevels
  open import Cubical.Data.Nat using (ℕ)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Fin.Base using (Fin; any?)
  open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
  open import Cubical.Relation.Nullary using (Discrete; yes; no)
  import Cubical.Data.Empty as Empty
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.TorsionTransfer using (Comm; module Torsion)
  open import ThreeByThree using (Period)
  open IsGroupHom

  module Along {X Y Z : Group₀} (E : GroupHom X Y) (H : GroupHom X Z) where
    private
      module A = GroupStr (snd X)
      module B = GroupStr (snd Y)
      module C = GroupStr (snd Z)

    module Finite {D : Group₀} {n : ℕ} (e : Fin n ≃ fst D) (dec : Discrete (fst Z))
        (P : GroupHom D X) (killed : (x : fst D) → isInKer E (fst P x))
        (exact : (x : fst X) → isInKer E x → isInIm P x)
        (t : GroupHom Z Z)
        (correct : (z : fst Z) → isInKer t z →
          T.∥ Σ[ x ∈ fst X ] isInKer E x × (fst H x ≡ z) ∥₁) where
      private
        f : Fin n → fst X
        f i = fst P (fst e i)

        abstract
          possible : (z : fst Z) → isInKer t z → T.∥ Σ[ i ∈ Fin n ] fst H (f i) ≡ z ∥₁
          possible z p = T.rec T.squash₁ (λ { (v , q , r) → T.map
            (λ { (u , l) → invEq e u , cong (fst H) (cong (fst P) (secEq e u) ∙ l) ∙ r })
            (exact v q) }) (correct z p)

          choose : (z : fst Z) → isInKer t z → Σ[ i ∈ Fin n ] fst H (f i) ≡ z
          choose z p with any? {n = n} {P = λ i → fst H (f i) ≡ z} (λ i → dec (fst H (f i)) z)
          ... | yes a = a
          ... | no a = Empty.rec (T.rec Empty.isProp⊥ a (possible z p))

      abstract
        adjust : (x : fst X) (z : fst Z) → fst t (fst H x) ≡ fst t z →
          Σ[ y ∈ fst X ] (fst E y ≡ fst E x) × (fst H y ≡ z)
        adjust x z p =
          let i , q = choose (z C.· C.inv (fst H x))
                (pres· (snd t) z _ ∙ cong₂ C._·_ (sym p) (presinv (snd t) _) ∙ C.·InvR _)
              v = f i
          in v A.· x , (pres· (snd E) v x ∙ cong (B._· fst E x) (killed (fst e i)) ∙ B.·IdL _) ,
            (pres· (snd H) v x ∙ cong (C._· fst H x) q ∙ sym (C.·Assoc _ _ _)
              ∙ cong (z C.·_) (C.·InvL _) ∙ C.·IdR _)

    module Double (c : Comm X)
        (joint : (x : fst X) → isInKer E x → isInKer H x → Period 2 X x) where
      private
        double = Torsion.scale X c 2
        abstract
          same : (x y : fst X) → fst E x ≡ fst E y → fst H x ≡ fst H y →
            fst double x ≡ fst double y
          same x y p q = sym (A.·IdR _) ∙ cong (fst double x A.·_) (sym (A.·InvL _))
            ∙ A.·Assoc _ _ _ ∙ cong (A._· fst double y)
              (cong (fst double x A.·_) (sym (presinv (snd double) y)) ∙ sym (pres· (snd double) x _)
               ∙ joint (x A.· A.inv y)
                 (pres· (snd E) x _ ∙ cong₂ B._·_ p (presinv (snd E) y) ∙ B.·InvR _)
                 (pres· (snd H) x _ ∙ cong₂ C._·_ q (presinv (snd H) y) ∙ C.·InvR _)) ∙ A.·IdL _

      Lifts : fst Y → Type
      Lifts y = Σ[ x ∈ fst X ] (fst E x ≡ y) × isInKer H x

      abstract
        lift-double : (y : fst Y) → T.∥ Lifts y ∥₁ → Σ[ x ∈ fst X ] fst E x ≡ (y B.· y)
        lift-double y = T.rec→Set (isSetLift y) action unique
          where
          isSetLift : (y : fst Y) → isSet (Σ[ x ∈ fst X ] fst E x ≡ (y B.· y))
          isSetLift y = Cubical.Foundations.HLevels.isSetΣ A.is-set (λ _ → isProp→isSet (B.is-set _ _))
          action : Lifts y → Σ[ x ∈ fst X ] fst E x ≡ (y B.· y)
          action (v , p , q) = fst double v ,
            homPresℤ· E v (pos 2) ∙ cong (pos 2 ℤ[ Y ]·_) p ∙ cong (y B.·_) (B.·IdR y)
          unique : (u v : Lifts y) → action u ≡ action v
          unique (u , h , s) (v , k , t) = Σ≡Prop (λ _ → B.is-set _ _) (same u v (h ∙ sym k) (s ∙ sym t))

      module Odd {L : Group₀} (d : GroupEquiv L L)
          (twice : (l : fst L) → fst (fst d) l ≡ GroupStr._·_ (snd L) l l)
          (zero : (y : fst Y) → T.∥ Lifts (y B.· y) ∥₁) where
        private
          half = invEq (fst d)
          abstract
            halve : (t : GroupHom L Y) (l : fst L) →
              (fst t (half l) B.· fst t (half l)) ≡ fst t l
            halve t l = sym (pres· (snd t) (half l) (half l))
              ∙ cong (fst t) (sym (twice (half l)) ∙ secEq (fst d) l)

        abstract
          descend : (t : GroupHom L Y) (l : fst L) → Σ[ x ∈ fst X ] fst E x ≡ fst t l
          descend t l =
            let v , q = lift-double (fst t (half l))
                  (subst (λ z → T.∥ Lifts z ∥₁) (halve t (half l)) (zero (fst t (half (half l)))))
            in v , q ∙ halve t l

open import Cubical.Data.Fin.Properties using (discreteFin)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Relation.Nullary using (EquivPresDiscrete)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import StableStems.Third using (third-stem)
open import HigherBinary using (module Stem18)
open import EighteenUpperColumns
open import EighteenRimDouble using (H₁₆; module C)
open import EighteenRimPeriod using (P; Marked; joint)
import EighteenUpperParity as Q
import EighteenWhiteheadChoice as Upper

private
  module X = GroupStr (snd Stem18.L)
  abstract
    twice : (v : fst Stem18.L) → fst (fst Stem18.twice) v ≡ (v X.· v)
    twice v = Σ≡Prop (λ _ → T.squash₁) refl

  module J = JointHopfLifting.Along E₁₆ H₁₆ using (module Double; module Finite)
  module D = J.Double (π'-comm 32 {A = S₊∙ 16}) joint using (module Odd)
  module L = D.Odd Stem18.twice twice Upper.doubled using (descend)
  module R = J.Finite {n = 24} (fst (third-stem 26))
    (EquivPresDiscrete (fst (third-stem 24)) discreteFin)
    P Sixteen.Current.killed (Sixteen.Current.preimage (12 , refl) (11 , refl)) Q.P.t Q.R.correct

  abstract
    choose : Σ[ x ∈ fst A₁₆ ] Marked x
    choose =
      let u , q = Upper.descend L.descend
          a = cong (fst from-seventeen) q ∙ Upper.suspends
          x , t , p = R.adjust u C.generator (cong fst (Q.reads u a))
      in x , cong (fst from-seventeen) t ∙ a , p

generator : fst A₁₆
generator = fst choose

marked : Marked generator
marked = snd choose
