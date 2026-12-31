{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ReadPrimary where

-- Read the primary splitting through an arbitrary chart, for example
-- at a later suspension or in a higher sphere-spectrum truncation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using
  (invGroupEquiv; GroupEquiv→GroupHom; makeIsGroupHom; compGroupHom; compGroupEquiv)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import StemThree.FiniteFamilyBound using (Bound)
open import DyadicPowers using (dyadic; natural)
open IsGroupHom

Primary : (X : Group₀) → fst X → Type
Primary X x = T.∥ Σ[ k ∈ ℕ ] dyadic X k x ≡ GroupStr.1g (snd X) ∥₁

module Along (K L A : Group₀) (e : GroupEquiv (DirProd K L) A)
  (r : ℕ) (exponent : (x : fst K) → dyadic K r x ≡ GroupStr.1g (snd K))
  (odd : (k : ℕ) (x : fst L) → dyadic L k x ≡ GroupStr.1g (snd L) → x ≡ GroupStr.1g (snd L))
  {X : Group₀} (f : GroupEquiv A X) where
  private
    module B = GroupStr (snd L)
    module C = GroupStr (snd X)

  chart : GroupEquiv (DirProd K L) X
  chart = compGroupEquiv e f

  private
    back = GroupEquiv→GroupHom (invGroupEquiv chart)
    left : GroupHom (DirProd K L) K
    left = fst , makeIsGroupHom (λ _ _ → refl)
    right : GroupHom (DirProd K L) L
    right = snd , makeIsGroupHom (λ _ _ → refl)
    include : GroupHom K (DirProd K L)
    include = (λ x → x , B.1g) , makeIsGroupHom (λ x y i → GroupStr._·_ (snd K) x y , sym (B.·IdR B.1g) i)

  binary : GroupHom X K
  binary = compGroupHom back left

  complement : GroupHom X L
  complement = compGroupHom back right

  put : GroupHom K X
  put = compGroupHom include (GroupEquiv→GroupHom chart)

  abstract
    vanishes : (x : fst X) → Primary X x → fst complement x ≡ B.1g
    vanishes x = T.rec (B.is-set _ _) (λ { (k , p) → odd k (fst complement x)
      (sym (natural complement k x) ∙ cong (fst complement) p ∙ pres1 (snd complement)) })

    read : (x : fst X) → Primary X x → fst put (fst binary x) ≡ x
    read x p = cong (λ z → fst (fst chart) (fst binary x , z)) (sym (vanishes x p))
      ∙ secEq (fst chart) x

    detects : (x : fst X) → fst complement x ≡ B.1g → dyadic X r x ≡ C.1g
    detects x h = cong (dyadic X r) (sym (secEq (fst chart) x)
        ∙ cong (λ z → fst (fst chart) (fst binary x , z)) h)
      ∙ sym (natural put r (fst binary x)) ∙ cong (fst put) (exponent _) ∙ pres1 (snd put)

    bound : {m : ℕ} → Bound m (fst K) → Bound m (Σ[ x ∈ fst X ] Primary X x)
    bound b l g = T.map (λ { (lab , equal) → lab , λ i j p → Σ≡Prop (λ _ → T.squash₁)
      (sym (read (fst (g i)) (snd (g i))) ∙ cong (fst put) (equal i j p) ∙ read (fst (g j)) (snd (g j))) })
      (b l (λ i → fst binary (fst (g i))))
