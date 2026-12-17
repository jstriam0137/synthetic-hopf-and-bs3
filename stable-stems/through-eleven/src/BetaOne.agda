{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BetaOne where

-- The integral Toda bracket ⟨α₁,α₁,α₁⟩ on S¹², with α₁ the
-- three-primary part of the stabilized quaternionic projection.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; snotz; _·_)
open import Cubical.Data.Int using (pos; pos·pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ→Fin; isHomℤ→Fin)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective; isInIm; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import StableStems.Range using (module Stem)
open import StableStems.Sixth using (exponent-two)
open import HigherStems.HopfPrimary using (ν; σ; module Three; module Seven)
open import HigherStems.ScalarComposition using (pinchMultiple; pinchMultiple-class)
open import StemSeven.Cyclic120 using (module Chart)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
import StemSeven.EtaPre as Pre
import HigherStems.Toda as Toda
import TodaTorsion

private
  open IsGroupHom
  -- Evaluate integer powers through the marked chart of the third stem.
  at : (k : ℕ) → GroupHom ℤGroup (Three.G k)
  at k = compGroupHom (ℤ→Fin 23 , isHomℤ→Fin 23) (GroupEquiv→GroupHom (third-stem k))

  abstract
    multiple : (k n i : ℕ) → pos n ℤ[ Three.G k ]· fst (at k) (pos i)
      ≡ fst (at k) (pos (n · i))
    multiple k n i = sym (homPresℤ· (at k) (pos i) (pos n))
      ∙ cong (fst (at k)) (sym (ℤ·≡· (pos n) (pos i)) ∙ sym (pos·pos n i))

-- 16 ≡ 1 modulo 3 and 16 ≡ 0 modulo 8.
abstract
  α₁ : (k : ℕ) → Three.Representative k
  α₁ k = pinchMultiple 16 (ν k)

  α₁-class : (k : ℕ) → ∣ α₁ k ∣₂ ≡ pos 16 ℤ[ Three.G k ]· ∣ ν k ∣₂
  α₁-class k = sym (pinchMultiple-class (Three.index k) 16 (ν k))

  coordinate : (k : ℕ) → fst (fst (third-stem k)) (16 , tt) ≡ ∣ α₁ k ∣₂
  coordinate k = sym (multiple k 16 1)
    ∙ cong (pos 16 ℤ[ Three.G k ]·_) (third-stem-at-one k) ∙ sym (α₁-class k)

  three : (k : ℕ) → pos 3 ℤ[ Three.G k ]· ∣ α₁ k ∣₂ ≡ GroupStr.1g (snd (Three.G k))
  three k = cong (pos 3 ℤ[ Three.G k ]·_) (sym (coordinate k))
    ∙ multiple k 3 16 ∙ pres1 (snd (third-stem k))

  nonzero : (k : ℕ) → ¬ (∣ α₁ k ∣₂ ≡ GroupStr.1g (snd (Three.G k)))
  nonzero k p = let e = fst (third-stem k) in snotz (cong fst (sym (retEq e (16 , tt))
    ∙ cong (invEq e) (coordinate k ∙ p ∙ sym (pres1 (snd (third-stem k))))
    ∙ retEq e (0 , tt)))

  step : (k : ℕ) → fst (fst (Three.step k)) ∣ α₁ k ∣₂ ≡ ∣ α₁ (suc k) ∣₂
  step k = cong (fst (fst (Three.step k))) (α₁-class k)
    ∙ homPresℤ· (GroupEquiv→GroupHom (Three.step k)) ∣ ν k ∣₂ (pos 16)
    ∙ sym (α₁-class (suc k))

-- The sixth stem has no nonzero three-torsion.
private
  module Six = Stem 6

  abstract
    sixth : (k : ℕ) (x : fst (Six.G k)) → pos 3 ℤ[ Six.G k ]· x ≡
      GroupStr.1g (snd (Six.G k)) → x ≡ GroupStr.1g (snd (Six.G k))
    sixth k x p =
      let e = Six.stabilize k
          f = GroupEquiv→GroupHom e
          y = invEq (fst e) x
          two : pos 2 ℤ[ Six.G k ]· x ≡ M.1g
          two = cong (pos 2 ℤ[ Six.G k ]·_) (sym (secEq (fst e) x))
            ∙ sym (homPresℤ· f y (pos 2)) ∙ cong (fst f) (exponent-two y) ∙ pres1 (snd f)
      in sym (M.·IdR x) ∙ cong (M._·_ x) (sym two) ∙ p
      where
      module M = GroupStr (snd (Six.G k))

    post-three : {A B : Group₀} (f : GroupHom A B) (x : fst A) →
      pos 3 ℤ[ A ]· x ≡ GroupStr.1g (snd A) → pos 3 ℤ[ B ]· fst f x ≡ GroupStr.1g (snd B)
    post-three f x p = sym (homPresℤ· f x (pos 3)) ∙ cong (fst f) p ∙ pres1 (snd f)

left : S₊∙ 15 →∙ S₊∙ 12
left = α₁ 7

middle : S₊∙ 18 →∙ S₊∙ 15
middle = α₁ 10

right : S₊∙ 21 →∙ S₊∙ 18
right = α₁ 13

module Bracket = Toda.Bracket left middle right
module Torsion = TodaTorsion.For left middle right
module Coset = Torsion.C
module Ten = Stem 10

representative : Bracket.LeftNull → Bracket.RightNull → Ten.Representative 0
representative = Bracket.representative

Candidate : Type₀
Candidate = Bracket.Candidate

abstract
  left-zero : ∣ left ∘∙ middle ∣₂ ≡ 1π' 18
  left-zero = sixth 4 ∣ left ∘∙ middle ∣₂
    (post-three (π'∘∙Hom 17 left) ∣ middle ∣₂ (three 10))

  right-zero : ∣ middle ∘∙ right ∣₂ ≡ 1π' 21
  right-zero = sixth 7 ∣ middle ∘∙ right ∣₂
    (post-three (π'∘∙Hom 20 middle) ∣ right ∣₂ (three 13))

  exists : T.∥ Candidate ∥₁
  exists = Bracket.from-null-classes left-zero right-zero

-- Both translations are products of classes in stems three and seven.
-- Multiplying by three removes the ambiguity. The resulting class
-- itself belongs to the image of postcomposition by α₁.
private
  onto : isSurjective Torsion.suspension
  onto y = T.∣ invEq (fst (Seven.step 5)) y , secEq (fst (Seven.step 5)) y ∣₁

  module Bound = Torsion.Shift (isConnectedSubtr 3 10 (sphereConnected 12)) 3 (three 13)
  module Read = Torsion.Common onto 3 (three 7) (three 13)
  G = Ten.G 0
  module M = GroupStr (snd G)

triple : fst (Ten.G 0)
triple = Read.multiple exists

computes : (c : Candidate) → triple ≡ pos 3 ℤ[ Ten.G 0 ]· fst c
computes = Read.computes exists

factors : isInIm Coset.post triple
factors = T.rec T.squash₁ (λ c → subst (isInIm Coset.post) (sym (computes c))
  (Bound.factor (fst c) (snd c))) exists

period : pos 3 ℤ[ G ]· triple ≡ M.1g
period = T.rec (M.is-set _ _) (λ { (v , e) →
  cong (pos 3 ℤ[ G ]·_) (sym e) ∙ Torsion.left-period onto 3 (three 7) v }) factors

nine : (x : fst G) → Bracket.Member x → pos 9 ℤ[ G ]· x ≡ M.1g
nine = Bound.bound onto 3 (three 7)

-- The two indeterminacy classes are 16 times the usual Hopf products.
σ·α₁ α₁·σ : fst G
σ·α₁ = fst Coset.pre ∣ σ 3 ∣₂
α₁·σ = fst Coset.post ∣ σ 6 ∣₂

σ·α₁-class : σ·α₁ ≡ pos 16 ℤ[ G ]· ∣ σ 3 ∘∙ ν 14 ∣₂
σ·α₁-class = cong (fst (π'∘∙Hom 21 (σ 3))) (step 13 ∙ α₁-class 14)
  ∙ homPresℤ· (π'∘∙Hom 21 (σ 3)) ∣ ν 14 ∣₂ (pos 16)

α₁·σ-class : α₁·σ ≡ pos 16 ℤ[ G ]· ∣ ν 7 ∘∙ σ 6 ∣₂
α₁·σ-class = cong (fst pre-σ) (α₁-class 7) ∙ homPresℤ· pre-σ ∣ ν 7 ∣₂ (pos 16)
  where pre-σ = Pre.With.At.by (σ 5) (S₊∙ 12)

private
  generates : (k : ℕ) (v : fst (Seven.G k)) →
    Σ[ n ∈ ℕ ] pos n ℤ[ Seven.G k ]· ∣ σ k ∣₂ ≡ v
  generates k v = n , cong (pos n ℤ[ Seven.G k ]·_) (sym (seventh-stem-at-one k))
    ∙ Chart.generates 239 (Seven.G k) (seventh-stem k) v
    where n = fst (invEq (fst (seventh-stem k)) v)

module Ambiguity = Torsion.Coordinates ∣ σ 3 ∣₂ ∣ σ 6 ∣₂ (generates 3) (generates 6) 1 1
  (Torsion.right-period 3 (three 13) ∣ σ 3 ∣₂)
  (Torsion.left-period onto 3 (three 7) ∣ σ 6 ∣₂)

-- The two coefficients range over Fin 3. No independence of the
-- products is assumed, so this gives at most nine distinct classes.
indeterminacy : (c : Candidate) (v : fst G) → Bracket.Member v ≡ Ambiguity.Orbit c v
indeterminacy = Ambiguity.exact

-- The shuffle gives the sharper result that three times a bracket
-- value lies on the single axis generated by α₁σ.
triple-on-axis : T.∥ Σ[ j ∈ Fin 3 ] Ambiguity.B.map j ≡ triple ∥₁
triple-on-axis = T.map (λ { (v , e) →
  fst (Ambiguity.B.index v) , snd (Ambiguity.B.index v) ∙ e }) factors

three-if-zero : α₁·σ ≡ M.1g → (c : Candidate) → pos 3 ℤ[ G ]· fst c ≡ M.1g
three-if-zero p c = sym (computes c) ∙ T.rec (M.is-set _ _)
  (λ { (v , e) → sym e ∙ Ambiguity.B.vanish p v }) factors

singleton-criterion : isProp Candidate ≡ ((σ·α₁ ≡ M.1g) × (α₁·σ ≡ M.1g))
singleton-criterion = Ambiguity.singleton-criterion exists

module IfProductsVanish (l : σ·α₁ ≡ M.1g) (r : α₁·σ ≡ M.1g) where
  open Ambiguity.Singleton l r public using (unique)

  β₁ : Candidate
  β₁ = Ambiguity.Singleton.canonical l r exists

  annihilated : pos 3 ℤ[ G ]· fst β₁ ≡ M.1g
  annihilated = three-if-zero r β₁
