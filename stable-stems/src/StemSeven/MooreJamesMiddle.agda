{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.MooreJamesMiddle where

-- Compute the middle even groups by a common argument. A divided
-- power generates the group on the base. Its restriction has order d
-- since Gysin identifies the kernel with the multiples of d.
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
open import StemSeven.MiddleCoordinates
open import StemSeven.MooreJamesGysin using (second; module Bundle)
open PlusBis

private
  π : R → L
  π = fst

  module Calculate (n k : ℕ) (a : coHom n L) (b : coHom (n +' 2) L)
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

  module Three = Calculate 4 1 D₂ D₃ fifth degree-four degree-six three
  module Four = Calculate 6 2 D₃ D₄ seventh degree-six eighth four

class₃ : coHom 6 R
class₃ = Three.class
class₄ : coHom 8 R
class₄ = Four.class

annihilate₃ : (x : coHom 6 R) → pos 3 ℤ[ coHomGr 6 R ]· x ≡ 0ₕ 6
annihilate₃ = Three.annihilate
annihilate₄ : (x : coHom 8 R) → pos 4 ℤ[ coHomGr 8 R ]· x ≡ 0ₕ 8
annihilate₄ = Four.annihilate

equivalence₃ : GroupEquiv (ℤGroup/ 3) (coHomGr 6 R)
equivalence₃ = Three.equivalence
equivalence₄ : GroupEquiv (ℤGroup/ 4) (coHomGr 8 R)
equivalence₄ = Four.equivalence

at-one₃ : fst (fst equivalence₃) (1 , tt) ≡ class₃
at-one₃ = Three.unit
at-one₄ : fst (fst equivalence₄) (1 , tt) ≡ class₄
at-one₄ = Four.unit

nonzero₃ : ¬ class₃ ≡ 0ₕ 6
nonzero₃ = Three.nonzero
nonzero₄ : ¬ class₄ ≡ 0ₕ 8
nonzero₄ = Four.nonzero
