{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SuspensionImage where

-- The sixfold suspension image and the size of π₁₄(S⁶).

module Descent where
  -- A four-coset cover of π₁₇(S⁹) modulo the image of π₁₁(S³).
  -- We label representatives. No section of a quotient or choice of
  -- desuspensions is required.
  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Data.Sum.Base as Sum using (_⊎_)
  import Cubical.HITs.PropositionalTruncation as PT
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInIm; isSurjective; IsGroupHom)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import StemThree.FiniteFamilyBound using (pair-label; pair-label-injective)
  open import UnstableClient using (nine-five)
  import LowDescent
  module D = LowDescent.Four
  module F = LowDescent.Five
  import SixDescent as S
  import SevenDescent as T
  import EightDescent as E

  module A = S.With.Along nine-five T.upper

  twofold : GroupHom D.A₃ S.A₅
  twofold = compGroupHom D.E₃ F.E₄

  sixfold : GroupHom D.A₃ E.A₉
  sixfold = compGroupHom twofold A.lower

  private
    module G = GroupStr (snd E.A₉)
    module B = GroupStr (snd E.A₈)

    abstract
      cancel : {H : Group₀} (x y b c : fst H) → b ≡ c →
        let open GroupStr (snd H) in (x · b) · inv (y · c) ≡ x · inv y
      cancel {H} x y b c q =
        cong ((x · b) ·_) (cong inv (cong (y ·_) (sym q)) ∙ GroupTheory.invDistr H y b)
        ∙ ·Assoc _ _ _ ∙ cong (_· inv y) (sym (·Assoc _ _ _) ∙ cong (x ·_) (·InvR b) ∙ ·IdR x)
        where open GroupStr (snd H)

    shift : Fin 2 → fst E.A₉
    shift (0 , _) = G.1g
    shift _ = fst E.E₈ E.ση₈

  V = Fin 2 × A.Stage

  value : V → fst E.A₉
  value (b , t) = fst A.h t G.· shift b

  compatible : (b : Fin 2) (t u : A.Stage) → fst A.h t ≡ fst A.h u →
    value (b , t) ≡ value (b , u)
  compatible b _ _ = cong (G._· shift b)

  label : V → Fin 4
  label (b , t) = pair-label (b , A.colour t)

  abstract
    onto-five : isSurjective twofold
    onto-five z = PT.map (λ { (v , p) → fst (D.desuspend v) ,
      cong (fst F.E₄) (snd (D.desuspend v)) ∙ p }) (F.onto z)

    cover : (x : fst E.A₉) → PT.∥ Σ[ v ∈ V ] value v ≡ x ∥₁
    cover x = PT.rec PT.squash₁ (λ { (t , q) → PT.rec PT.squash₁ (λ { (u , r) →
      PT.map (λ { (v , s) → finish t v (s ∙ r) q }) (A.cover u) }) (T.descent t) }) (E.descend x)
      where
      finish : (t : fst E.A₇) (v : A.Stage) → fst A.h v ≡ fst T.upper t →
        (x ≡ fst T.upper t) ⊎ (x ≡ fst E.E₈ (fst E.E₇ t B.· E.ση₈)) → Σ[ w ∈ V ] value w ≡ x
      finish t v r = Sum.rec (λ q → (fzero , v) , G.·IdR _ ∙ r ∙ sym q)
        (λ q → (fone , v) , cong (G._· shift fone) r
          ∙ sym (IsGroupHom.pres· (snd E.E₈) (fst E.E₇ t) E.ση₈) ∙ sym q)

    same : (x y : V) → label x ≡ label y →
      isInIm sixfold (value x G.· G.inv (value y))
    same (b , t) (c , u) p = PT.rec PT.squash₁ (λ { (z , r) →
      PT.map (λ { (a , q) → a , cong (fst A.lower) q ∙ r
        ∙ sym (cancel {E.A₉} (fst A.h t) (fst A.h u) (shift b) (shift c)
          (cong shift (cong fst equal))) }) (onto-five z) }) (A.same t u (cong snd equal))
      where
      equal : (b , A.colour t) ≡ (c , A.colour u)
      equal = pair-label-injective p

module SixSize where
  -- The even James invariants give twelve distinct elements in the
  -- suspension kernel. Four distinct images can be lifted independently.
  open import Cubical.Foundations.Prelude hiding (Cube; lower)
  open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
  open import Cubical.Functions.Embedding using (_↪_; Equiv→Embedding; compEmbedding)
  open import Cubical.Data.Nat using (ℕ; _·_; inj-sm·)
  open import Cubical.Data.Nat.Order using (<-·ˡ)
  open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
  open import Cubical.Data.Nat.Mod using (_mod_; <→mod≡id)
  open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
  open import Cubical.Data.Int using (pos; pos·pos)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.HITs.PropositionalTruncation as PT
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; isMono; isInKer; IsGroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compGroupEquiv;
    GroupEquiv→GroupHom; invGroupEquiv)
  open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ→Fin; isHomℤ→Fin; ℤ/2-elim)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
  open import StemThree.FiniteFamilyBound using (finite-choice)
  open import StableStems.Third using (third-stem)
  open import SplitKernel using (C₂; Cube)
  open import EightDescent using (A₉)
  open Descent using (module A; value; compatible; cover)
  open import SixDescent using (A₅; A₆; G; H; p; i; module R)
  import LargeFamily

  C₂₄ = ℤGroup/ 24

  private
    module B = GroupStr (snd G)
    module Y = GroupStr (snd A₉)
    module C = GroupStr (snd Cube)
    module F = GroupStr (snd C₂)
    open IsGroupHom
    e : GroupEquiv C₂₄ H
    e = third-stem 5
    project : GroupHom G C₂₄
    project = compGroupHom p (GroupEquiv→GroupHom (invGroupEquiv e))
    module Even (K : Group₀) (c : GroupEquiv C₂₄ K) where
      residue : GroupHom ℤGroup K
      residue = compGroupHom (ℤ→Fin 23 , isHomℤ→Fin 23) (GroupEquiv→GroupHom c)

      even : Fin 12 → fst K
      even a = pos 2 ℤ[ K ]· fst residue (pos (fst a))

      abstract
        index : (a : Fin 12) → fst (invEq (fst c) (even a)) ≡ 2 · fst a
        index a = cong (λ z → fst (invEq (fst c) z)) (sym (homPresℤ· residue (pos (fst a)) (pos 2))
            ∙ cong (fst residue) (sym (ℤ·≡· (pos 2) (pos (fst a))) ∙ sym (pos·pos 2 (fst a))))
          ∙ cong fst (retEq (fst c) (ℤ→Fin 23 (pos (2 · fst a))))
          ∙ <→mod≡id _ 24 (<-·ˡ {k = 1} (<ᵗ→< {n = fst a} {m = 12} (snd a)))

        distinguish : {a b : Fin 12} → even a ≡ even b → a ≡ b
        distinguish {a} {b} q = toℕ-injective {k = 12} (inj-sm· {m = 1} {l = fst a} {n = fst b}
          (sym (index a) ∙ cong (λ z → fst (invEq (fst c) z)) q ∙ index b))

    open Even H e
    abstract
      onto : (g : fst A₉) → PT.∥ Σ[ b ∈ Fin 2 ] Σ[ t ∈ fst G ] value (b , t) ≡ g ∥₁
      onto g = PT.map (λ { ((b , t) , q) → b , t , q }) (cover g)

    james : GroupEquiv G A₆
    james = R.equivalence (0 , refl)

    Family = (a : Fin 12) → Σ[ w ∈ fst G ] (fst p w ≡ even a) × isInKer A.h w

  module On (hom : GroupHom Cube A₉) (mono : isMono hom) where
    private
      abstract
        enough : Family → PT.∥ Fin 48 ↪ fst G ∥₁
        enough w = LargeFamily.lower A.h (λ b t → value (b , t)) onto compatible hom mono
          (λ a → fst (w a)) (λ {a} {b} q → distinguish {a} {b}
            (sym (fst (snd (w a))) ∙ cong (fst p) q ∙ fst (snd (w b)))) (λ a → snd (snd (w a)))

        many : PT.∥ Fin 48 ↪ fst G ∥₁
        many = PT.rec PT.squash₁ enough
          (finite-choice (λ a → A.correct (fst residue (pos (fst a)))))

    abstract
      lower : PT.∥ Fin 48 ↪ fst A₆ ∥₁
      lower = PT.map (compEmbedding (Equiv→Embedding (fst james))) many

    -- Once the source is known to have order two, the projection to
    -- the third stem and one of the three coordinates on A₉ suffice.
    module With (nine : GroupEquiv Cube A₉) (five : GroupEquiv C₂ A₅)
      (survives : ¬ (fst A.lower (fst (fst five) (1 , tt)) ≡ Y.1g)) where
      private
        y = fst (fst five) (1 , tt)
        z = fst i y
        h = compGroupHom A.h (GroupEquiv→GroupHom (invGroupEquiv nine))

        abstract
          nonzero : ¬ (fst h z ≡ C.1g)
          nonzero r = survives (cong (fst A.upper) (sym (R.realize-bottom y))
            ∙ sym (secEq (fst nine) (fst A.h z)) ∙ cong (fst (fst nine)) r ∙ pres1 (snd nine))

          kernel : (x : fst G) → isInKer project x → PT.∥ (x ≡ B.1g) ⊎ (x ≡ z) ∥₁
          kernel x q = PT.map (λ { (v , t) → cases (invEq (fst five) v)
            (sym t ∙ cong (fst i) (sym (secEq (fst five) v))) })
            (R.exact (0 , refl) x (sym (secEq (fst e) (fst p x))
              ∙ cong (fst (fst e)) q ∙ pres1 (snd e)))
            where
            P : fst C₂ → Type₀
            P b = x ≡ fst i (fst (fst five) b) → (x ≡ B.1g) ⊎ (x ≡ z)
            cases : (b : fst C₂) → P b
            cases = ℤ/2-elim {A = P}
              (λ t → inl (t ∙ cong (fst i) (pres1 (snd five)) ∙ pres1 (snd i))) inr

      abstract
        chart : GroupEquiv (DirProd C₂₄ C₂) A₆
        chart = compGroupEquiv (LargeFamily.classify many project h z nonzero kernel) james
