{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveVectorProducts where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; module PlusBis)
open import Cubical.Data.Vec.Base as V using (Vec; []; _∷_)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomFun)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Algebra.MilnorProjection using (twoPower)
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP
import HopfInvariantOne.Geometry.ProjectivePowerCoordinates as P
import HopfInvariantOne.Geometry.ProjectivePowerExponents as E
import HopfInvariantOne.Geometry.ProjectiveExternalCupTensor as Tensor
import HopfInvariantOne.Geometry.ProjectiveMonomialCartan as M
import HopfInvariantOne.Geometry.ProjectiveDyadicExpansion as D
import HopfInvariantOne.Geometry.ProjectiveLabeledVector as Vc
import HopfInvariantOne.Geometry.EMTaggedCupCoefficients as Tag
import HopfInvariantOne.SteenrodSource.CohomologyCartan as Cartan

module On (X : Type₀) where
  module T = Tag.Tag X using (Class; pull; composite)
  module C = Cartan.Construction X using (cupH⁺)
  module A = M.At X (X → RP.X) (λ f → f) using (realize; read; module Q)
  cup : T.Class → T.Class → T.Class
  cup (p , x) (q , y) = p + q , C.cupH⁺ p q x y
  actual : ∀ {r} → Vec (X → RP.X) (suc r) → Vec ℕ (suc r) → T.Class
  actual ls xs = M.degree m , A.realize m
    where m = D.decode (Vc.monomial ls xs)

private
  natural : ∀ {X Y : Type₀} (f : X → Y) (x y : On.T.Class Y) →
    On.T.pull X f (On.cup Y x y) ≡ On.cup X (On.T.pull X f x) (On.T.pull X f y)
  natural {X} {Y} f (p , u) (q , v) = cong (p + q ,_) (proof u v)
    where
    proof : (x : coHom p ℤ/2 Y) (y : coHom q ℤ/2 Y) → coHomFun (p + q) f (On.C.cupH⁺ Y p q x y) ≡ On.C.cupH⁺ X p q (coHomFun p f x) (coHomFun q f y)
    proof = ST.elim2 (λ _ _ → ST.isSetPathImplicit) (λ _ _ → refl)

precompose : ∀ {r} {X Y : Type₀} (f : X → Y) (ls : Vec (Y → RP.X) (suc r)) (xs : Vec ℕ (suc r)) →
  On.actual X (V.map (λ l x → l (f x)) ls) xs ≡ On.T.pull X f (On.actual Y ls xs)
precompose {zero} {X} f (l ∷ []) (h ∷ []) = sym (On.T.composite X f l (twoPower h , RP.gen (twoPower h)))
precompose {suc r} {X} {Y} f (l ∷ ls) (h ∷ xs) = cong₂ (On.cup X) (precompose f ls xs)
  (sym (On.T.composite X f l (twoPower h , RP.gen (twoPower h)))) ∙ sym (natural f (On.actual Y ls xs) (On.T.pull Y l (twoPower h , RP.gen (twoPower h))))

axes : (r : ℕ) → Vec (P.Product r → RP.X) (suc r)
axes zero = (λ x → x) ∷ []
axes (suc r) = snd ∷ V.map (λ l x → l (x .fst)) (axes r)
exponents : ∀ r → Vec ℕ (suc r) → E.Exponents r
exponents zero (h ∷ []) = twoPower h
exponents (suc r) (h ∷ xs) = exponents r xs , twoPower h

cross : ∀ r → On.T.Class (P.Product r) → ℕ → On.T.Class (P.Product (suc r))
cross r (p , u) q = p + q , Tensor.At.cross (P.Product r) p q u
product : (r : ℕ) → E.Exponents r → On.T.Class (P.Product r)
product zero a = a , RP.gen a
product (suc r) (v , a) = cross r (product r v) a

represents : ∀ r (xs : Vec ℕ (suc r)) → On.actual (P.Product r) (axes r) xs ≡ product r (exponents r xs)
represents zero (h ∷ []) = cong (twoPower h ,_) (ST.elim {B = λ c → coHomFun (twoPower h) (λ x → x) c ≡ c}
  (λ _ → ST.isSetPathImplicit) (λ _ → refl) (RP.gen (twoPower h)))
represents (suc r) (h ∷ xs) = cong (λ u → On.cup (P.Product (suc r)) u (On.T.pull (P.Product (suc r)) snd (twoPower h , RP.gen (twoPower h))))
  (precompose fst (axes r) xs) ∙ cong (λ z → cross r z (twoPower h)) (represents r xs)

basis-product : (r d : ℕ) (i : P.Index r d) → (d , P.basis r d i) ≡ product r (E.axes r d i)
basis-product zero d i = refl
basis-product (suc r) d (j , i) = cong (d ,_) (sym (P.external r d j i))
  ∙ sym (ΣPathP (e , subst-filler (P.H (suc r)) e (Tensor.At.cross (P.Product r) p q (P.basis r p i))))
  ∙ cong (λ z → cross r z q) (basis-product r p i)
  where
  p = P.D.p d j
  q = P.D.q d j
  e = sym (PlusBis.+'≡+ p q) ∙ P.D.degree d j

named : ∀ r d v (e : E.weight r v ≡ d) → product r v ≡ (d , P.basis r d (E.label r d v e))
named r d v e = cong (product r) (sym (E.reads r d v e)) ∙ sym (basis-product r d (E.label r d v e))
