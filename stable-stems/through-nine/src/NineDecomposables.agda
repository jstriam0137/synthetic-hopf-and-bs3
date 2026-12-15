{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineDecomposables where

-- At cutoff nine, multiplication by η is the inclusion of the first
-- two coordinates. In particular every class in the image has a
-- unique factor in degree eight, even before propositional truncation.
open import Cubical.Foundations.Prelude hiding (Cube; lift)
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (fzero≠fone)
open import Cubical.Data.Sigma using (≡-×; Σ≡Prop)
import Cubical.Data.Sum.Base as Sum
open import Cubical.Data.Sum using (_⊎_; inl; inr; isProp⊎)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; GroupEquiv; IsGroupHom; isInKer; isMono; isInjective; isSurjective; bijIso)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; GroupEquiv→GroupHom; compGroupHom; invGroupEquiv;
   isPropIsMono; BijectionIsoToGroupEquiv)
open import Cubical.Algebra.Group.Exact using (IsExact; im∈ker; ker∈im)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
import Cubical.HITs.PropositionalTruncation as T
open import SpectrumCharts using (G; module Products)
open SpectrumCharts.Products using (image)
open import NineSpectrum using (ν³; σ·η²; ν̄·η; ση·η)
open import NineSpectrumCone using (Factors; multiply)
open import SplitKernel using (C₂; Klein; Cube; a₁; a₂; a₃)
import EighthClassification as Eight

X = G 8 1
Y = G 9 0

private
  open IsGroupHom
  module A = GroupStr (snd Y)
  module B = GroupStr (snd C₂)
  module V = GroupStr (snd Cube)
  e₈ = Eight.spectrum 1
  f = compGroupHom (GroupEquiv→GroupHom e₈) multiply
  proj : GroupHom Cube C₂
  proj = (λ v → snd (snd v)) , makeIsGroupHom (λ _ _ → refl)

  initial : fst Cube → fst Klein
  initial (u , v , t) = u , v

  axis : GroupHom C₂ Cube
  fst axis b = B.1g , B.1g , b
  snd axis = makeIsGroupHom (λ _ _ → refl)

  abstract
    first : fst f Eight.e₁ ≡ ν³
    first = cong (λ x → fst multiply (image 8 1 x)) Eight.first ∙ ν̄·η

    second : fst f Eight.e₂ ≡ σ·η²
    second = cong (λ x → fst multiply (image 8 1 x)) Eight.second ∙ ση·η

include : fst Klein → fst Cube
include (u , v) = u , v , B.1g

module For (e : GroupEquiv Cube Y)
  (cube : fst (fst e) a₁ ≡ ν³) (sigma : fst (fst e) a₂ ≡ σ·η²)
  {W U : Group₀} (test : GroupHom Y W) (bottom : GroupHom W U)
  (at-nine : IsExact multiply test) (at-cone : IsExact test bottom) where
  private
    s = fst e
    t = fst e₈

  third : GroupHom Y C₂
  third = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) proj

  μ : fst Y
  μ = fst s a₃

  read : fst Y → fst X
  read x = fst t (initial (invEq s x))

  abstract
    coordinates : (v : fst Klein) → fst multiply (fst t v) ≡ fst s (include v)
    coordinates (i , j) = ℤ/2-elim {A = λ u → (v : fst C₂) → At (u , v)}
      (ℤ/2-elim {A = λ v → At (B.1g , v)}
        (pres1 (snd f) ∙ sym (pres1 (snd e))) two)
      (ℤ/2-elim {A = λ v → At ((1 , tt) , v)}
        one (pres· (snd f) Eight.e₁ Eight.e₂ ∙ cong₂ A._·_ one two
          ∙ sym (pres· (snd e) a₁ a₂))) i j
      where
      At : fst Klein → Type₀
      At v = fst f v ≡ fst s (include v)
      one : At Eight.e₁
      one = first ∙ sym cube
      two : At Eight.e₂
      two = second ∙ sym sigma

    bits : (x : fst X) → invEq s (fst multiply x) ≡ include (invEq t x)
    bits x = cong (invEq s) (cong (fst multiply) (sym (secEq t x))
      ∙ coordinates (invEq t x)) ∙ retEq s (include (invEq t x))

    retract : (x : fst X) → read (fst multiply x) ≡ x
    retract x = cong (λ v → fst t (initial v)) (bits x) ∙ secEq t x

    injective : isMono multiply
    injective {x} {y} p = sym (retract x) ∙ cong read p ∙ retract y

    unique : (x : fst Y) → isProp (Factors x)
    unique x (u , p) (v , q) = Σ≡Prop (λ _ → A.is-set _ _) (injective {u} {v} (p ∙ sym q))

    zero : (x : fst Y) → Factors x → isInKer third x
    zero x (u , p) = cong (fst third) (sym p) ∙ cong (fst proj) (bits u)

    factor : (x : fst Y) → isInKer third x → Factors x
    factor x p = read x , coordinates (initial (invEq s x))
      ∙ cong (fst s) (≡-× refl (≡-× refl (sym p))) ∙ secEq s x

    exact : (x : fst Y) → Factors x ≡ isInKer third x
    exact x = hPropExt (unique x) (B.is-set _ _) (zero x) (factor x)

    last : fst third μ ≡ (1 , tt)
    last = cong (fst proj) (retEq s a₃)

    indecomposable : ¬ Factors μ
    indecomposable p = fzero≠fone {k = 0} (sym (zero μ p) ∙ last)

    onto : isSurjective third
    onto b = T.∣ fst s (B.1g , B.1g , b) , cong (fst proj) (retEq s (B.1g , B.1g , b)) ∣₁

  -- Restriction to the bottom cell of Cη₁₇ has kernel C₂.
  -- The third coordinate determines the class on this cone.
  private
    module L = GroupStr (snd W)
    K = kerGroup bottom
    lift = compGroupHom axis (GroupEquiv→GroupHom e)
    evaluate = compGroupHom lift test

    hom : GroupHom C₂ K
    fst hom b = fst evaluate b , im∈ker (at-cone (fst evaluate b)) T.∣ fst lift b , refl ∣₁
    snd hom = makeIsGroupHom λ i j → kerGroup≡ bottom (pres· (snd evaluate) i j)

    abstract
      calculate : (v : fst Cube) → fst test (fst s v) ≡ fst evaluate (snd (snd v))
      calculate (i , j , b) = cong (fst test) (cong (fst s) (sym expand)
        ∙ pres· (snd e) (include (i , j)) (fst axis b))
        ∙ pres· (snd test) (fst s (include (i , j))) (fst lift b)
        ∙ cong (L._· fst evaluate b) (im∈ker (at-nine (fst s (include (i , j))))
          T.∣ fst (fst e₈) (i , j) , coordinates (i , j) ∣₁) ∙ L.·IdL _
        where
        expand : include (i , j) V.· fst axis b ≡ (i , j , b)
        expand = ≡-× (B.·IdR i) (≡-× (B.·IdR j) (B.·IdL b))

      factorization : (x : fst Y) → fst test x ≡ fst evaluate (fst third x)
      factorization x = cong (fst test) (sym (secEq s x)) ∙ calculate (invEq s x)

      mono : isInjective hom
      mono b p = sym (cong (λ v → snd (snd v)) (retEq s (fst axis b)))
        ∙ T.rec (B.is-set _ _) (zero (fst lift b)) (ker∈im (at-nine (fst lift b)) (cong fst p))

      covers : isSurjective hom
      covers (w , p) = T.map (λ { (x , q) → fst third x ,
        kerGroup≡ bottom (sym (factorization x) ∙ q) }) (ker∈im (at-cone w) p)

  chart : GroupEquiv C₂ K
  chart = BijectionIsoToGroupEquiv (bijIso hom mono covers)

  abstract
    generator : fst (fst (fst chart) (1 , tt)) ≡ fst test μ
    generator = refl

    reads : (x : fst Y) → fst test x ≡ fst (fst (fst chart) (fst third x))
    reads = factorization

    nonzero : ¬ isInKer test μ
    nonzero p = indecomposable (T.rec (unique μ) (λ q → q) (ker∈im (at-nine μ) p))

    alternatives : (w : fst W) → isInKer bottom w → (w ≡ L.1g) ⊎ (w ≡ fst test μ)
    alternatives w p = decide (invEq (fst chart) (w , p)) (cong fst (secEq (fst chart) (w , p)))
      where
      R : fst C₂ → Type₀
      R i = fst (fst (fst chart) i) ≡ w → (w ≡ L.1g) ⊎ (w ≡ fst test μ)
      decide : (i : fst C₂) → R i
      decide = ℤ/2-elim {A = R}
        (λ q → inl (sym q ∙ cong fst (pres1 (snd chart)))) (λ q → inr (sym q ∙ generator))

-- Specialization to the Moore chart of the ninth stem.
open import MuClassification using (Candidate; exists)
open import MuReadout using (W)
open import NineSpectrumCone using (test; bottom; at-nine; at-cone)
open import NineClassification using (spectrum; cube; sigma; moore; μ)

module On (c : Candidate) = For (spectrum c 0) (cube c) (sigma c)
  test bottom at-nine at-cone

private
  module L = GroupStr (snd W)

stabilized : Candidate → fst Y
stabilized c = Products.image 9 0 (μ c)

abstract
  injective : isMono multiply
  injective = T.rec (isPropIsMono multiply) (λ c → On.injective c) exists

  products : (c : Candidate) (x : fst Y) → Factors x ≡ isInKer (On.third c) x
  products = On.exact

  indecomposable : (c : Candidate) → ¬ Factors (stabilized c)
  indecomposable c p = On.indecomposable c (subst Factors (sym (moore c)) p)

  detected : (c : Candidate) → ¬ isInKer test (stabilized c)
  detected c p = On.nonzero c (cong (fst test) (moore c) ∙ p)

  cone-kernel : T.∥ GroupEquiv C₂ (kerGroup bottom) ∥₁
  cone-kernel = T.map On.chart exists

  independent : (c d : Candidate) → fst test (stabilized c) ≡ fst test (stabilized d)
  independent c d = Sum.rec (λ z → Empty.rec (detected c z))
    (λ p → p ∙ cong (fst test) (moore d))
    (On.alternatives d (fst test (stabilized c))
      (im∈ker (at-cone (fst test (stabilized c))) T.∣ stabilized c , refl ∣₁))

-- A canonical representative on the cone, obtained without choosing
-- a low Moore representative.
generator : fst W
generator = T.rec→Set L.is-set (λ c → fst test (stabilized c)) independent exists

abstract
  computes : (c : Candidate) → generator ≡ fst test (stabilized c)
  computes c = cong (T.rec→Set L.is-set (λ d → fst test (stabilized d)) independent)
    (T.squash₁ exists T.∣ c ∣₁)

  nonzero : ¬ (generator ≡ L.1g)
  nonzero p = T.rec Empty.isProp⊥ (λ c → detected c (sym (computes c) ∙ p)) exists

  alternatives : (w : fst W) → isInKer bottom w → (w ≡ L.1g) ⊎ (w ≡ generator)
  alternatives w p = T.rec (isProp⊎ (L.is-set _ _) (L.is-set _ _)
    (λ q r → nonzero (sym r ∙ q))) decide exists
    where
    decide : (c : Candidate) → (w ≡ L.1g) ⊎ (w ≡ generator)
    decide c = Sum.rec inl (λ q → inr (q ∙ cong (fst test) (moore c) ∙ sym (computes c)))
      (On.alternatives c w p)
