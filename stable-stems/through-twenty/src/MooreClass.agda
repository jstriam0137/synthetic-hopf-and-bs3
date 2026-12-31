{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreClass where

-- The first square of a class on the cone of twice the identity.
-- A spherical restriction detects it on the ordinary Moore space.
open import Cubical.Foundations.Prelude
import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Sum.Base using (inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (∙Π; ∙Π∘∙)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.MooreFundamentalSquare as Moore
import HopfInvariantOne.Geometry.SphericalInitialLifts as Sphere
import StemThree.MooreSquareReadout as Square
import SuspensionDoubling as Double
import AdamsDoubleReadout as Read
open import AdamsTerms using (H)
open import SteenrodOnClasses using (first)
open import BinaryLine using (module Line)
import FirstSquare as One
open IsGroupHom

module At (k : ℕ) (X : Pointed₀) (x : coHomRed (2 + k) ℤ/2 X) where
  n = 2 + k
  m = suc n
  module D = Double.At X
  module U = LES.Suspension ℤ/2 n
  module E = LES.Sequence D.double ℤ/2 m
  module F = Exact.Functor ℤ/2 m
  module R = Read.At k
  S = D.S
  C = E.C.Cofiber
  q = E.C.quotient
  a = fst (U.up {A = X}) x
  private module A = Line (H S m) a
  Target = EM∙ ℤ/2 m

  Extension : Type
  Extension = Σ[ f ∈ (C →∙ Target) ] coHomFun∙ m q ST.∣ f ∣₂ ≡ a

  abstract
    exists : T.∥ Extension ∥₁
    exists = T.rec T.squash₁ (λ t → ST.elim
      {B = λ y → coHomFun∙ m q y ≡ a → T.∥ Extension ∥₁}
      (λ _ → isProp→isSet (Cubical.Foundations.HLevels.isPropΠ λ _ → T.squash₁))
      (λ f p → T.∣ f , p ∣₁) (fst t) (snd t))
      (E.E.kernel-to-image a (D.Binary.zero-mod-two n a))

  module Class (y : coHomRed m ℤ/2 C) (extends : coHomFun∙ m q y ≡ a) where
    private
      module B = Line (H C (suc m)) (fst E.connecting a)
      t = fst (first {C} m) y

      module Pull (u : R.S →∙ X) (nonzero : R.Reads u x) where
        module V = D.Along (suc k) u
        i = idfun∙ (S₊∙ m)
        square : D.double ∘∙ V.s ≡ V.s ∘∙ Sphere.Initial.twice (suc k)
        square = V.natural ∙ sym (∙Π∘∙ n i i V.s ∙ cong₂ ∙Π (∘∙-idˡ V.s) (∘∙-idˡ V.s))
        module M = Square.At (suc k) D.double V.s V.s square
        g = M.S.map

        bottom : ¬ (coHomFun∙ m M.M.quotient (coHomFun∙ m g y) ≡ 0ₕ∙ m)
        bottom z = nonzero (U.up-injective {A = R.S}
          (sym (F.compose M.M.quotient g y
            ∙ F.homotopy (g ∘∙ M.M.quotient) (q ∘∙ V.s) (λ _ → refl) y
            ∙ sym (F.compose V.s q y) ∙ cong (coHomFun∙ m V.s) extends
            ∙ U.up-natural u x) ∙ z ∙ sym (pres1 (snd (U.up {A = R.S})))))

        detects : ¬ (t ≡ 0ₕ∙ (suc m))
        detects e = Moore.At.detects (suc k) (coHomFun∙ m g y) bottom
          (sym (One.standard m M.output-path (coHomFun∙ m g y))
            ∙ cong M.raise (sym (One.natural g m y) ∙ cong (coHomFun∙ (suc m) g) e
              ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} (suc m) g))) ∙ M.raise-zero)

    abstract
      square : R.Hit X x → ((r : coHomRed m ℤ/2 S) → A.Span r) →
        fst (first {S} m) a ≡ 0ₕ∙ (suc m) → t ≡ fst E.connecting a
      square hit spans zero-a = T.rec (ST.squash₂ _ _) (λ t′ →
        B.nonzero t (T.rec T.squash₁ classify kernel) (Pull.detects (fst t′) (snd t′))) hit
        where
        kernel : isInIm E.connecting t
        kernel = E.kernel-quotient-image-connecting t
          (One.natural q m y ∙ cong (fst (first {S} m)) extends ∙ zero-a)
        classify : (Σ[ z ∈ coHomRed m ℤ/2 S ] fst E.connecting z ≡ t) → B.Span t
        classify (z , p) = T.map (λ where
          (inl e) → inl (sym p ∙ cong (fst E.connecting) e ∙ pres1 (snd E.connecting))
          (inr e) → inr (sym p ∙ cong (fst E.connecting) e)) (spans z)
