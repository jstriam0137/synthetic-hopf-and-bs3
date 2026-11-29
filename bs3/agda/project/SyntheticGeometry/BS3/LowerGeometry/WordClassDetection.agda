{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.WordClassDetection where

-- Actual class residues detect nullhomotopy.  A square root of every
-- required word defect produces a multiplicative section of the same
-- class extension; conversely a null axial class has square residues.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed.Base
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.EilenbergMacLane1 as EM
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Instances.Bool using (BoolGroup)
open import Cubical.Algebra.AbGroup.Base using (AbGroup→Group)
open import SyntheticGeometry.BS3.LowerGeometry.CentralExtensionData
open import SyntheticGeometry.BS3.LowerGeometry.DoubleLoopTransport
import SyntheticGeometry.Cellular.LowerOrbit.Classes as Classes
import SyntheticGeometry.BS3.LowerGeometry.ClassExtension as Class
import SyntheticGeometry.BS3.LowerGeometry.ClassWordWitness as J
import SyntheticGeometry.BS3.LowerGeometry.ExtensionWords as L
import SyntheticGeometry.BS3.LowerGeometry.RelativeClassSection as Relative
import SyntheticGeometry.BS3.LowerGeometry.RelatorWords as Words
import SyntheticGeometry.BS3.Octahedral.BinaryOctahedral as B
import SyntheticGeometry.BS3.Octahedral.Subgroups as S
import SyntheticGeometry.BS3.FiniteExtensions.TwoGeneratorWord as W
import SyntheticGeometry.BS3.FiniteExtensions.DicyclicPresentation as P
import SyntheticGeometry.BS3.FiniteExtensions.DicyclicRelators as Relations
import SyntheticGeometry.BS3.FiniteExtensions.DicyclicSplitting as DS
import SyntheticGeometry.BS3.FiniteExtensions.BinarySplitting as BS
import SyntheticGeometry.BS3.FiniteExtensions.SignSplitting as SS
import SyntheticGeometry.BS3.FiniteExtensions.SplitLiftResidues as Split

Half : ∀ {ℓ} {X : Type ℓ} {x : X} → Double x → Type ℓ
Half k = PT.∥ Σ[ v ∈ Double _ ] v ∙ v ≡ k ∥₁

carry-half-back : ∀ {ℓ} {X : Type ℓ} {x y : X}
  (p : x ≡ y) (k : Double x) → Half (carry p k) → Half k
carry-half-back {x = x} p = J
  (λ y p → (k : Double x) → Half (carry p k) → Half k)
  (λ k h → subst Half (carry-refl k) h) p

carry-half : ∀ {ℓ} {X : Type ℓ} {x y : X}
  (p : x ≡ y) (k : Double x) → Half k → Half (carry p k)
carry-half p k = PT.map λ { (v , square) → carry p v ,
  sym (carry-product p v v) ∙ cong (carry p) square }

sign-words : Unit → W.Word
sign-words = Words.sign
binary-words : Unit → W.Word
binary-words = Words.binary
axial-words : Bool → W.Word
axial-words = Words.axial

sign-relations : (i : Unit) → W.value BoolGroup false true (sign-words i)
  ≡ GroupStr.1g (BoolGroup .snd)
sign-relations _ = refl
binary-relations : (i : Unit) → W.value B.binary-octahedral-group B.a B.c (binary-words i)
  ≡ GroupStr.1g (B.binary-octahedral-group .snd)
binary-relations _ = refl
axial-relations : (i : Bool) → W.value S.Q16 P.axial P.edge-q (axial-words i)
  ≡ GroupStr.1g (S.Q16 .snd)
axial-relations true = Relations.Quaternion.reverse
axial-relations false = Relations.Quaternion.half

Section : ∀ {ℓG ℓE ℓA} {G : Group ℓG} (e : ExtensionData G ℓE ℓA)
  → Type (ℓ-max ℓG ℓE)
Section {G = G} e = Σ[ h ∈ GroupHom G (total e) ]
  ((g : G .fst) → proj e .fst (h .fst g) ≡ g)

Doubles : ∀ {ℓG ℓE ℓA} {G : Group ℓG} {a c : G .fst}
  {e : ExtensionData G ℓE ℓA} → L.Lifts e a c → W.Word → Type (ℓ-max ℓE ℓA)
Doubles {e = e} s w = PT.∥ Σ[ v ∈ coeff e .fst ]
  L.has s w (GroupStr._·_ (AbGroup→Group (coeff e) .snd) v v) ∥₁

module Solve {ℓG ℓI ℓY : Level} (G : Group ℓG) (a c : G .fst)
  {I : Type ℓI} (words : I → W.Word) (Y : Pointed ℓY)
  (level-Y : isOfHLevel 4 (typ Y)) where
  private
    module Witness = J.Witnesses G a c words Y level-Y using (Classes; witness)
  from-halves
    : (solve : (e : ExtensionData G (ℓ-max ℓG ℓY) ℓY) (s : L.Lifts e a c)
      → ((k l : coeff e .fst) → vert e .fst k ≡ vert e .fst l → k ≡ l)
      → ((i : I) → Doubles s (words i)) → PT.∥ Section e ∥₁)
    → (z : Witness.Classes) (d : I → Double (pt Y))
    → Witness.witness z d → ((i : I) → Half (d i))
    → z ≡ Classes.zero Y
  from-halves solve z d = PT.rec (isPropΠ (λ _ → ST.squash₂ _ _)) representative
    where
    representative : (Σ[ f ∈ ((EM.EM₁ G , EM.embase) →∙ Y) ]
      (ST.∣ f .fst ∣₂ ≡ z) ×
      (Σ[ s ∈ L.Lifts (FromClass.bundle G (typ Y) level-Y (f .fst)) a c ]
        ((i : I) → Σ[ k ∈ Double (f .fst EM.embase) ]
          L.has s (words i) k × (carry (f .snd) k ≡ d i))))
      → ((i : I) → Half (d i)) → z ≡ Classes.zero Y
    representative (f , fc , s , values) even = PT.rec (ST.squash₂ _ _)
      (λ { (h , right) → sym fc ∙ cong ST.∣_∣₂
        (funExt (λ x → sym (FromClass.section-to-null G (typ Y) level-Y (f .fst) h right x) ∙ f .snd)) })
      (solve e s E.vertical-injective each)
      where
      e = FromClass.bundle G (typ Y) level-Y (f .fst)
      module E = Class.Extension G (typ Y) level-Y (f .fst) using (vertical-injective)
      each : (i : I) → Doubles s (words i)
      each i = PT.map
        (λ { (v , vv) → v , values i .snd .fst ∙ cong (vert e .fst) (sym vv) })
        (carry-half-back (f .snd) (values i .fst)
          (subst Half (sym (values i .snd .snd)) (even i)))

sign-solver : ∀ {ℓE ℓA} (e : ExtensionData BoolGroup ℓE ℓA) (s : L.Lifts e false true)
  → ((k l : coeff e .fst) → vert e .fst k ≡ vert e .fst l → k ≡ l)
  → ((i : Unit) → Doubles s (sign-words i)) → PT.∥ Section e ∥₁
sign-solver e s faithful even = PT.map
  (λ { (v , vv) → D.split-if-square v
    (faithful _ _ (sym vv ∙ sym (D.defect .snd))) }) (even tt)
  where
  module D = SS.Extension e (L.first-lift s) (L.over-first s) using (defect; split-if-square)

binary-solver : ∀ {ℓE ℓA} (e : ExtensionData B.binary-octahedral-group ℓE ℓA)
  (s : L.Lifts e B.a B.c)
  → ((k l : coeff e .fst) → vert e .fst k ≡ vert e .fst l → k ≡ l)
  → ((i : Unit) → Doubles s (binary-words i)) → PT.∥ Section e ∥₁
binary-solver e s faithful even = PT.map
  (λ { (v , vv) → D.split-if-half v
    (faithful _ _ (sym vv ∙ sym (D.second-defect .snd))) }) (even tt)
  where
  module D = BS.Extension e (L.first-lift s) (L.second-lift s) (L.over-first s) (L.over-second s)
    using (second-defect; split-if-half)

axial-solver : ∀ {ℓE ℓA} (e : ExtensionData S.Q16 ℓE ℓA) (s : L.Lifts e P.axial P.edge-q)
  → ((k l : coeff e .fst) → vert e .fst k ≡ vert e .fst l → k ≡ l)
  → ((i : Bool) → Doubles s (axial-words i)) → PT.∥ Section e ∥₁
axial-solver e s faithful even = PT.rec PT.squash₁
  (λ { (u , uu) → PT.map (λ { (v , vv) → D.split-if-even u v
    (faithful _ _ (sym uu ∙ sym (D.reverse-defect .snd)))
    (faithful _ _ (sym vv ∙ sym (D.half-defect .snd))) }) (even false) }) (even true)
  where
  module D = DS.Quaternion e (L.first-lift s) (L.second-lift s) (L.over-first s) (L.over-second s)
    using (reverse-defect; half-defect; split-if-even)

module Results {ℓ : Level} (Y : Pointed ℓ) (level-Y : isOfHLevel 4 (typ Y)) where
  sign-null = Solve.from-halves BoolGroup false true sign-words Y level-Y sign-solver
  binary-null = Solve.from-halves B.binary-octahedral-group B.a B.c binary-words Y level-Y binary-solver
  axial-null = Solve.from-halves S.Q16 P.axial P.edge-q axial-words Y level-Y axial-solver

  private
    module Axis = J.Witnesses S.Q16 P.axial P.edge-q axial-words Y level-Y using (Classes; witness)
  axial-even : (z : Axis.Classes) (d : Bool → Double (pt Y))
    → Axis.witness z d → z ≡ Classes.zero Y → (i : Bool) → Half (d i)
  axial-even z d = PT.rec (isPropΠ2 (λ _ _ → PT.squash₁)) representative
    where
    representative : (Σ[ f ∈ ((EM.EM₁ S.Q16 , EM.embase) →∙ Y) ]
      (ST.∣ f .fst ∣₂ ≡ z) ×
      (Σ[ s ∈ L.Lifts (FromClass.bundle S.Q16 (typ Y) level-Y (f .fst)) P.axial P.edge-q ]
        ((i : Bool) → Σ[ k ∈ Double (f .fst EM.embase) ]
          L.has s (axial-words i) k × (carry (f .snd) k ≡ d i))))
      → z ≡ Classes.zero Y → (i : Bool) → Half (d i)
    representative (f , fc , s , values) zero i = PT.rec PT.squash₁ finish (Classes.class-path (fc ∙ zero))
      where
      e = FromClass.bundle S.Q16 (typ Y) level-Y (f .fst)
      module E = Class.Extension S.Q16 (typ Y) level-Y (f .fst) using (vertical-injective)
      module Defect = DS.Quaternion e (L.first-lift s) (L.second-lift s)
        (L.over-first s) (L.over-second s) using (reverse-defect; half-defect)
      finish : f .fst ≡ (λ _ → pt Y) → Half (d i)
      finish same = subst Half (values i .snd .snd)
        (carry-half (f .snd) (values i .fst) local)
        where
        null : (x : EM.EM₁ S.Q16) → f .fst EM.embase ≡ f .fst x
        null x = cong (λ f → f EM.embase) same ∙ sym (cong (λ f → f x) same)
        section = Relative.Absolute.split S.Q16 (typ Y) level-Y (f .fst) null
        module Read = Split.Quaternion e (L.first-lift s) (L.second-lift s)
          (L.over-first s) (L.over-second s) (section .fst) (section .snd)
          E.vertical-injective using (even-defects)
        at : (i : Bool) → Half (values i .fst)
        at true = PT.∣ Read.even-defects .fst , Read.even-defects .snd .snd .fst
          ∙ E.vertical-injective _ _ (Defect.reverse-defect .snd ∙ values true .snd .fst) ∣₁
        at false = PT.∣ Read.even-defects .snd .fst , Read.even-defects .snd .snd .snd
          ∙ E.vertical-injective _ _ (Defect.half-defect .snd ∙ values false .snd .fst) ∣₁
        local : Half (values i .fst)
        local = at i
