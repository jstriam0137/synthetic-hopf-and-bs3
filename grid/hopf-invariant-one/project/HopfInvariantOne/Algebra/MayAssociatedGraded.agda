{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayAssociatedGraded where

-- The genuine associated graded of the checked May filtration:
-- Gr_p = F_p / image(F_(p-1) → F_p), with F_(-1)=0. Its cofaces
-- and differential are induced from the actual full Milnor maps.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using
  (_≤_; _<_; ≤-sucℕ; ≤SumLeft; zero-≤; suc-≤-suc; pred-≤-pred; ¬-<-zero)
open import Cubical.Data.FinData.Base using (Fin)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Unit using (UnitAbGroup)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import Cubical.Data.Empty as Empty
import Cubical.HITs.FreeComMonoids.Base as FCM
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Comparison.QuotientImage as QI
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.ImageQuotientMap as IQM
import HopfInvariantOne.Algebra.MayFiltration as Filtration
import HopfInvariantOne.Algebra.MayCoproductFiltration as Filtered
import HopfInvariantOne.Algebra.CosimplicialDifferential as CD

module F (n : ℕ) = Filtration.Construction n

Lower : ℕ → ℕ → AbGroup ℓ-zero
Lower zero n = UnitAbGroup
Lower (suc p) n = F.Filtered n p

lowerInclusion : (p n : ℕ) → AbGroupHom (Lower p n) (F.Filtered n p)
lowerInclusion zero n = trivGroupHom
lowerInclusion (suc p) n = F.enlarge n p (suc p) ≤-sucℕ

module Quotient (p n : ℕ) = QI.ImageQuotient (Lower p n) (F.Filtered n p) (lowerInclusion p n)

Gr : ℕ → ℕ → AbGroup ℓ-zero
Gr p n = Quotient.Quotient p n

lowerFace : (p n : ℕ) → Fin (suc (suc n)) → AbGroupHom (Lower p n) (Lower p (suc n))
lowerFace zero n position = idGroupHom
lowerFace (suc p) n position = Filtered.face p n position

face-square : (p n : ℕ) (position : Fin (suc (suc n))) (x : Lower p n .fst)
  → lowerInclusion p (suc n) .fst (lowerFace p n position .fst x)
    ≡ Filtered.face p n position .fst (lowerInclusion p n .fst x)
face-square zero n position x = sym (IsGroupHom.pres1 (Filtered.face 0 n position .snd))
face-square (suc p) n position x = kerGroup≡ (F.Level.discard (suc n) (suc p)) refl

module FaceMap (p n : ℕ) (position : Fin (suc (suc n))) = IQM.Construction
  (Lower p n) (F.Filtered n p) (Lower p (suc n)) (F.Filtered (suc n) p)
  (lowerInclusion p n) (lowerInclusion p (suc n))
  (lowerFace p n position) (Filtered.face p n position) (face-square p n position)

face : (p n : ℕ) → Fin (suc (suc n)) → AbGroupHom (Gr p n) (Gr p (suc n))
face p n position = FaceMap.hom p n position

cofaces : (p : ℕ) → CD.Cofaces (Gr p)
cofaces p .CD.Cofaces.face = face p
cofaces p .CD.Cofaces.cosimplicial n i j order =
  SQ.elimProp (λ _ → Quotient.Qg.is-set p (suc (suc n)) _ _)
    (λ x → cong (Quotient.class p (suc (suc n)))
      (CD.Cofaces.cosimplicial (Filtered.cofaces p) n i j order x))

double-zero : (p n : ℕ) (x : Gr p n .fst)
  → AbGroupStr._+_ (Gr p n .snd) x x ≡ AbGroupStr.0g (Gr p n .snd)
double-zero p n = SQ.elimProp (λ _ → Quotient.Qg.is-set p n _ _)
  (λ x → cong (Quotient.class p n) (Filtered.double-zero p n x))

module Differential (p : ℕ) = CD.Differential (Gr p) (cofaces p) (double-zero p)

d : (p n : ℕ) → AbGroupHom (Gr p n) (Gr p (suc n))
d p = Differential.d p

d-squared : (p n : ℕ) (x : Gr p n .fst)
  → d p (suc n) .fst (d p n .fst x) ≡ AbGroupStr.0g (Gr p (suc (suc n)) .snd)
d-squared p = Differential.d-squared p

d-on-class : (p n : ℕ) (x : F.Filtered n p .fst)
  → d p n .fst (Quotient.class p n x) ≡ Quotient.class p (suc n) (Filtered.d p n .fst x)
d-on-class p n x = sym (CD.HomSummation.preserves-sum (Quotient.classHom p (suc n))
  (suc (suc n)) (λ position → Filtered.face p n position .fst x))

lower-class-zero : (p n : ℕ) (x : Lower p n .fst)
  → Quotient.class p n (lowerInclusion p n .fst x) ≡ Quotient.Qg.0g p n
lower-class-zero p n x = Quotient.image→class-zero p n (lowerInclusion p n .fst x) PT.∣ x , refl ∣₁

monomialClass : (n p : ℕ) (m : F.W.M.Monomial n) → F.W.weight n m ≤ p → Gr p n .fst
monomialClass n p m bound = Quotient.class p n (F.monomial n p m bound)

class-below : (n p : ℕ) (m : F.W.M.Monomial n) (bound : F.W.weight n m ≤ p)
  → F.W.weight n m < p → monomialClass n p m bound ≡ Quotient.Qg.0g p n
class-below n zero m bound strict = Empty.rec (¬-<-zero strict)
class-below n (suc p) m bound strict = Quotient.image→class-zero (suc p) n
  (F.monomial n (suc p) m bound)
  PT.∣ F.monomial n p m (pred-≤-pred strict) , kerGroup≡ (F.Level.discard n (suc p)) refl ∣₁

module Binary (n : ℕ) where
  module W = F.W n
  open W using (Variable; cost; weight)
  open W.M using (Monomial; power)

  binaryMonomial : Variable → ℕ → Monomial
  binaryMonomial v k = power FCM.⟦ v ⟧ (CF.twoPower k)

  square-bound : (v : Variable) (k : ℕ)
    → weight (binaryMonomial v k FCM.· binaryMonomial v k) ≤ cost v + cost v
  square-bound v k = subst (_≤ cost v + cost v)
    (sym (W.weight-square (binaryMonomial v k) ∙ W.weight-binary-generator v k)) ≤SumLeft

  square-strict : (v : Variable) (k : ℕ)
    → weight (binaryMonomial v k FCM.· binaryMonomial v k) < cost v + cost v
  square-strict v k = subst (weight (binaryMonomial v k FCM.· binaryMonomial v k) <_)
    (cong₂ _+_ (W.weight-binary-generator v k) (W.weight-binary-generator v k))
    (W.weight-square-lowers (binaryMonomial v k)
      (subst (1 ≤_) (sym (W.weight-binary-generator v k)) (suc-≤-suc zero-≤)))

  binary-square-class-zero : (v : Variable) (k : ℕ)
    → monomialClass n (cost v + cost v) (binaryMonomial v k FCM.· binaryMonomial v k) (square-bound v k)
      ≡ Quotient.Qg.0g (cost v + cost v) n
  binary-square-class-zero v k = class-below n (cost v + cost v)
    (binaryMonomial v k FCM.· binaryMonomial v k) (square-bound v k) (square-strict v k)
