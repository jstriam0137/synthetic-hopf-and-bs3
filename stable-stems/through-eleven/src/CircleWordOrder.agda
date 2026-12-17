{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleWordOrder where

-- The seventh divided power gives the integral order in H¹⁴ of
-- the circle bundle over ΩS³. Step exposes the calculation from
-- StemSeven.MooreJamesMiddle for use at arbitrary even degrees.
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (isSetℕ)
open import Cubical.ZCohomology.RingStructure.GradedCommutativity using (gradedComm-⌣)
open import StemSeven.JamesPowers using (W; quintic)
import StemSeven.WordDerivative as D
open import NineJamesPowers using (sextic)
open import NineJamesCoefficient using (D₆)
open import SeventhDividedPower using (septic; seventh)
open import JamesMixedFourteen using (D₇)
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; snotz; module PlusBis)
open import Cubical.Data.Nat.Mod using (<→mod≡id; zero-charac)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary.Base using (¬_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ→Fin; isHomℤ→Fin)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·; rUnitℤ·ℤ; gen₁-by)
open import Cubical.Algebra.AbGroup.Properties using (multₗHom)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws
import StemThree.CyclicPower as Powers
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.MooreJamesCell using (R)
open import StemSeven.JamesPowers using (mul)
open import StemSeven.WordCoordinates
open import StemSeven.MooreJamesGysin using (second; module Bundle)
open PlusBis

private
  π : R → L
  π = fst

module Step (n k : ℕ) (a : coHom n L) (b : coHom (n +' 2) L)
  (odd : (x : coHom (suc n) L) → x ≡ 0ₕ (suc n))
  (u : Integral n a) (v : Integral (n +' 2) b)
  (power : a ⌣ D₁ ≡ mul (suc (suc k)) b) where

  m = n +' 2
  d = suc (suc k)
  Z = ℤGroup/ d
  module V = GroupStr (snd Z)
  G = coHomGr m R
  class = coHomFun m π b

  abstract
    pull : (x : coHom n L) (y : coHom 2 L) →
      coHomFun m π (x ⌣ y) ≡ coHomFun n π x ⌣ coHomFun 2 π y
    pull = ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ _ _ → refl

    killed : mul d class ≡ 0ₕ m
    killed = sym (homPresℤ· (Bundle.p-hom m) b (pos d))
      ∙ cong (coHomFun m π) (sym power) ∙ pull a D₁
      ∙ cong (coHomFun n π a ⌣_) (second (coHomFun 2 π D₁)) ∙ ⌣-0ₕ n 2 _

    generator : (x : coHom m R) → PT.∥ Σ[ j ∈ ℤ ] x ≡ j ℤ[ G ]· class ∥₁
    generator x = PT.map (λ { (y , p) → fst (gen y) ,
      (sym p ∙ cong (coHomFun m π) (snd (gen y))
       ∙ homPresℤ· (Bundle.p-hom m) b (fst (gen y))) })
      (Bundle.KerSusp∘ϕ⊂Im-p n x (odd _))
      where
      gen : gen₁-by (coHomGr m L) b
      gen = generated m b v

    annihilate : (x : coHom m R) → mul d x ≡ 0ₕ m
    annihilate x = PT.rec (ST.squash₂ _ _) (λ { (j , eq) →
      cong (mul d) eq ∙ homPresℤ· (multₗHom (coHomGroup m R) (pos d)) class j
      ∙ cong (j ℤ[ G ]·_) killed ∙ rUnitℤ· G j }) (generator x)

  module P = Powers.Generated G class (suc k) killed

  read : GroupHom (coHomGr m L) Z
  read = compGroupHom (GroupIso→GroupHom (fst v)) (ℤ→Fin (suc k) , isHomℤ→Fin (suc k))

  lc : GroupHom (coHomGr 2 L) (coHomGr m L)
  lc = (a ⌣_) , makeIsGroupHom (leftDistr-⌣ n 2 a)

  rc : coHom 2 L → GroupHom (coHomGr n L) (coHomGr m L)
  rc y = (_⌣ y) , makeIsGroupHom (λ x x' → rightDistr-⌣ n 2 x x' y)

  abstract
    value : (j : ℕ) → fst read (mul j b) ≡ ℤ→Fin (suc k) (pos j)
    value j = cong (ℤ→Fin (suc k))
      (homPresℤ· (GroupIso→GroupHom (fst v)) b (pos j)
        ∙ cong (pos j ℤ[ ℤGroup ]·_) (snd v) ∙ rUnitℤ·ℤ (pos j))

    hit : isInKer read (a ⌣ D₁)
    hit = cong (fst read) power ∙ value d ∙ toℕ-injective {k = d} (zero-charac d)

    extend : (A : Group₀) (g : fst A) → gen₁-by A g →
      (p : GroupHom A Z) → isInKer p g → (x : fst A) → isInKer p x
    extend A g gen p h x = cong (fst p) (snd (gen x))
      ∙ homPresℤ· p g (fst (gen x)) ∙ cong (fst (gen x) ℤ[ Z ]·_) h
      ∙ rUnitℤ· Z (fst (gen x))

    product : (x : coHom n L) (y : coHom 2 L) → isInKer read (x ⌣ y)
    product x y = extend (coHomGr n L) a (generated n a u)
      (compGroupHom (rc y) read)
      (extend (coHomGr 2 L) D₁ (generated 2 D₁ bottom)
        (compGroupHom lc read) hit y) x

    detects : (x : coHom m L) → isInKer (Bundle.p-hom m) x → isInKer read x
    detects x p = PT.rec (V.is-set _ _) (λ { (y , q) →
      cong (fst read) (sym q) ∙ product y Bundle.e }) (Bundle.Ker-p⊂Im-⌣e n x p)

    injective : isInjective P.hom
    injective i p = sym (toℕ-injective {k = d} {fj = ℤ→Fin (suc k) (pos (fst i))} {fk = i}
      (<→mod≡id (fst i) d (<ᵗ→< {n = fst i} {m = d} (snd i))))
      ∙ sym (value (fst i)) ∙ detects (mul (fst i) b)
        (homPresℤ· (Bundle.p-hom m) b (pos (fst i)) ∙ p)

    unit : P.map (1 , tt) ≡ class
    unit = rUnitₕ m class

    onto : isSurjective P.hom
    onto x = PT.map (λ { (j , q) → (j ℤ[ Z ]· (1 , tt)) ,
      (homPresℤ· P.hom (1 , tt) j ∙ cong (j ℤ[ G ]·_) unit ∙ sym q) }) (generator x)

    nonzero : ¬ class ≡ 0ₕ m
    nonzero p = snotz (cong fst (injective (1 , tt) (unit ∙ p)))

  bij : BijectionIso Z G
  BijectionIso.fun bij = P.hom
  BijectionIso.inj bij = injective
  BijectionIso.surj bij = onto

  equivalence : GroupEquiv Z G
  equivalence = BijectionIsoToGroupEquiv bij

-- Transport the leading-letter derivative of the sixth and
-- seventh word functions to the loop-space coordinates.
private
  pull : (n : ℕ) → GroupIso (coHomGr n W) (coHomGr n L)
  pull n = coHomIso n (equivToIso encode)

  shift : (n : ℕ) → GroupIso (coHomGr (2 +' n) L) (coHomGr n L)
  shift n = compGroupIso (invGroupIso (pull (2 +' n)))
    (compGroupIso (D.On.shift n) (pull n))

  from-word : (n : ℕ) (f : W → coHomK n) → coHom n L
  from-word n f = coHomFun n (fst encode) ST.∣ f ∣₂

  next : (n : ℕ) (f : W → coHomK (2 +' n)) (d : W → coHomK n) → D.On.Law n f d →
    Integral n (from-word n d) → Integral (2 +' n) (from-word (2 +' n) f)
  next n f d law (e , p) = compGroupIso (shift n) e ,
    (cong (Iso.fun (fst e)) (cong (Iso.fun (fst (pull n)))
      (cong (Iso.fun (fst (D.On.shift n))) (Iso.ret (fst (pull (2 +' n))) ST.∣ f ∣₂)
        ∙ D.On.compute n f d law)) ∙ p)

  raise-zero : (n : ℕ) → ((x : coHom n L) → x ≡ 0ₕ n) →
    (x : coHom (2 +' n) L) → x ≡ 0ₕ (2 +' n)
  raise-zero n low x = sym (Iso.ret (fst (shift n)) x)
    ∙ cong (Iso.inv (fst (shift n))) (low _) ∙ IsGroupHom.pres1 (snd (invGroupIso (shift n)))

abstract
  twelve : Integral 12 D₆
  twelve = next 10 sextic quintic (λ _ _ → refl) tenth

  thirteen : (x : coHom 13 L) → x ≡ 0ₕ 13
  thirteen = raise-zero 11 (raise-zero 9 ninth)

  fourteen : Integral 14 D₇
  fourteen = next 12 septic sextic (λ _ _ → refl) twelve

  seven : D₆ ⌣ D₁ ≡ mul 7 D₇
  seven = gradedComm-⌣ 12 2 D₆ D₁
    ∙ cong (λ p → subst (λ n → coHom n L) p (D₁ ⌣ D₆))
      (isSetℕ _ _ (+'-comm 2 12) refl)
    ∙ transportRefl _ ∙ seventh (fst encode)

module Fourteen = Step 12 5 D₆ D₇ thirteen twelve fourteen seven
