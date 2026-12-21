{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreNormalized where

-- The remaining test need only distinguish the two normalized Moore
-- lifts. No additivity, definition off this fibre, or chosen chart
-- is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEq; secEq; retEq)
open import Cubical.Foundations.HLevels using (isSetΠ; isPropΠ)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (Σ≡Prop; ≡-×)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import MuClassification using (C₂; SplitCharts; simultaneous; module Charts)
open import NineGeometric using (A)
open import NineGeometricKernel using (b)
open import NineDetector using (Choice; module Complements)
open import MooreEta using (H)
open import MooreLiftChoice using (Lifts; fibre; choice; restore)
open import MooreDetector using (test; section; normalized; iε; on-axis)
open IsGroupHom

private
  module X = GroupStr (snd H)
  module F = GroupStr (snd C₂)
  module B = GroupStr (snd A)
  o i : fst C₂
  o = 0 , tt
  i = 1 , tt

Normalized = Σ[ v ∈ Lifts ] isInKer test (fst v)

value : Normalized → fst H
value x = fst (fst x)

point : Choice → Normalized
point p = restore (o , p) , normalized (fst p)

pair : Choice ≃ Normalized
pair = isoToEquiv (iso point (λ x → choice (fst x))
  (λ { (v , t) → Σ≡Prop (λ _ → F.is-set _ _)
    (cong restore (≡-× (sym t) refl) ∙ retEq fibre v) })
  (λ p → cong snd (secEq fibre (o , p))))

Separates : (Normalized → fst C₂) → Type₀
Separates tag = (x y : Normalized) → value y ≡ value x X.· iε → ¬ (tag x ≡ tag y)

module At (t : SplitCharts) where
  private
    e = Complements.enumerate t
    g = Charts.twelve-three t
  enumerate : fst C₂ ≃ Normalized
  enumerate = compEquiv e pair

  abstract
    shift : value (fst enumerate i) ≡ value (fst enumerate o) X.· iε
    shift = cong (fst section) (pres· (snd g) (o , i) (i , o)
        ∙ cong (fst (fst g) (o , i) B.·_) (Charts.mark t))
      ∙ pres· (snd section) (fst (fst g) (o , i)) b
      ∙ cong (value (fst enumerate o) X.·_) on-axis

module Select (tag : Normalized → fst C₂) (different : Separates tag) where
  private
    Selected = Σ[ x ∈ Normalized ] tag x ≡ o
    module From (t : SplitCharts) where
      e = At.enumerate t
      h : fst C₂ → fst C₂
      h x = tag (fst e x)

      apart : ¬ (h o ≡ h i)
      apart = different _ _ (At.shift t)

      abstract
        injective : (a b : fst C₂) → h a ≡ h b → a ≡ b
        injective a b = ℤ/2-elim {A = λ k → h k ≡ h b → k ≡ b}
          (ℤ/2-elim {A = λ k → h o ≡ h k → o ≡ k}
            (λ _ → refl) (λ p → Empty.rec (apart p)) b)
          (ℤ/2-elim {A = λ k → h i ≡ h k → i ≡ k}
            (λ p → Empty.rec (apart (sym p))) (λ _ → refl) b) a

        unique : isProp Selected
        unique (x , p) (y , q) = Σ≡Prop (λ _ → F.is-set _ _)
          (sym (secEq e x) ∙ cong (fst e) (injective (invEq e x) (invEq e y)
            (cong tag (secEq e x) ∙ p ∙ sym q ∙ cong tag (sym (secEq e y))))
            ∙ secEq e y)

        take : Selected
        take = ℤ/2-elim {A = λ k → h o ≡ k → Selected}
          (λ p → fst e o , p)
          (λ p → ℤ/2-elim {A = λ k → h i ≡ k → Selected}
            (λ q → fst e i , q)
            (λ q → Empty.rec (apart (p ∙ sym q))) (h i) refl) (h o) refl

    unique : isProp Selected
    unique = T.rec isPropIsProp From.unique simultaneous

  chosen : Selected
  chosen = T.rec unique From.take simultaneous

  complement : Choice
  complement = choice (fst (fst chosen))

-- An equivalent geometric target can be phrased entirely on the
-- right nullhomotopies, before taking connected components.
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
import SpectrumCharts
open SpectrumCharts.Products using (image)
open import NinthStemCandidate using (module Bracket)
open import Epsilon using (ε)
open import MooreEta using (D)
open import MooreEtaIso using (included; sphere)
import MooreVariation as R

ε₁₂ : fst D
ε₁₂ = fst (fst sphere) (image 8 1 ε)

private
  Ready : Lifts → Type₀
  Ready v = isInKer test (fst v)

Test = (q : Bracket.RightNull) → Ready (R.lift q) → fst C₂
Changes : Test → Type₀
Changes d = (q r : Bracket.RightNull) (p : Ready (R.lift q)) (s : Ready (R.lift r)) →
  R.difference q r ≡ ε₁₂ → ¬ (d q p ≡ d r s)

module FromNull (d : Test) (changes : Changes d) where
  private
    index = invEq R.classification

    read : (u : R.Systems) → Ready (R.coextend u) → fst C₂
    read = ST.elim (λ _ → isSetΠ λ _ → F.is-set) d

    abstract
      compare : (u v : R.Systems) (p : Ready (R.coextend u)) (s : Ready (R.coextend v)) →
        fst (R.coextend v) ≡ fst (R.coextend u) X.· iε → ¬ (read u p ≡ read v s)
      compare = ST.elim2
        (λ _ _ → isProp→isSet (isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → Empty.isProp⊥))
        (λ q r p s h → changes q r p s (included {R.difference q r} {ε₁₂}
          (GroupTheory.·CancelL H (fst (R.lift q)) (sym (R.variation q r) ∙ h))))

    tag : Normalized → fst C₂
    tag (v , t) = read (index v) (subst Ready (sym (secEq R.classification v)) t)

    separates : Separates tag
    separates (v , t) (w , u) h = compare (index v) (index w)
      (subst Ready (sym (secEq R.classification v)) t)
      (subst Ready (sym (secEq R.classification w)) u)
      (cong fst (secEq R.classification w) ∙ h
        ∙ cong (λ z → fst z X.· iε) (sym (secEq R.classification v)))

  open Select tag separates public using (chosen; complement)
