{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinCochainNull where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
import Cubical.Data.Sum.Base as S
open import Cubical.HITs.Pushout.Base using (inl; inr; push; cofib∙)
open import HopfInvariantOne.Geometry.ColoredJoinSkeleton
open import HopfInvariantOne.Geometry.ColoredJoinCells
open import HopfInvariantOne.Geometry.ColoredJoinFacetIncidence using (Label; read)
open import HopfInvariantOne.Geometry.ColoredJoinAttachingMaps
import HopfInvariantOne.Geometry.CofiberCounit as C

open import Cubical.Homotopy.Loopspace using (Ω)
open import HopfInvariantOne.Geometry.ColoredJoinCochain

module At (ps : Colors) (s : ℕ) (u : Face ps s) (l : Label ps s) (Z : Pointed₀) (φ : parameter ps s u → typ (Loops s Z)) where
  q = coordinate ps s u Z φ
  a = attachment ps s l
  f = into (pair s)
  g = step (skeleton ps) s
  record Null : Type₀ where
    field
      disk : (d : Disk s) → pt Z ≡ value q (read ps s l d)
      side : (b : boundary (pair s)) → PathP (λ i → pt Z ≡ value q (square a b i))
        (disk (f b)) (null q (attach a b))
  open Null
  restriction : cofib∙ f →∙ Z
  restriction = on-layer q ∘∙ C.cofiber-map∙ f g (attach a) (read ps s l) (square a)

  realize : Null → restriction ≡ const∙ _ _
  realize z = cong (_∘∙ C.cofiber-map∙ f g (attach a) (read ps s l) (square a)) first
    ∙ C.extension-after-cofiber-map∙ f g (attach a) (read ps s l) (square a) (pt Z) (value q) (null q)
    ∙ cong (C.cofiber-extension∙ f (pt Z) (λ x → value q (read ps s l x))) (funExt repair)
    ∙ ΣPathP (funExt contract , refl)
    where
    first : on-layer q ≡ C.cofiber-extension∙ g (pt Z) (value q) (null q)
    first = ΣPathP (funExt (λ { (inl tt) → refl ; (inr x) → refl ; (push x j) → refl }) , refl)
    repair : (b : boundary (pair s)) → null q (attach a b) ∙ cong (value q) (sym (square a b)) ≡ disk z (f b)
    repair b = (λ i → side z b (~ i) ∙ (λ j → value q (square a b ((~ i) ∧ ~ j))))
      ∙ sym (rUnit (disk z (f b)))
    contract : (x : typ (cofib∙ f)) →
      C.cofiber-extension∙ f (pt Z) (λ d → value q (read ps s l d)) (λ b → disk z (f b)) .fst x ≡ pt Z
    contract (inl tt) = refl
    contract (inr d) = sym (disk z d)
    contract (push b j) i = disk z (f b) (j ∧ ~ i)

open At.Null

nonselected : (ps : Colors) (s : ℕ) (u v : Face ps s) (z : parameter ps s v) (Z : Pointed₀) (φ : parameter ps s u → typ (Loops s Z)) → (u ≡ v → ⊥) → At.Null ps s u (v , z) Z φ
nonselected [] s () v z Z φ neq
disk (nonselected (P ∷ ps) zero (S.inl u) (S.inl v) z Z φ neq) = disk (nonselected ps zero u v z Z φ (λ e → neq (cong S.inl e)))
disk (nonselected (P ∷ ps) zero (S.inl u) (S.inr tt) z Z φ neq) d = refl
disk (nonselected (P ∷ ps) zero (S.inr tt) (S.inl v) z Z φ neq) d = refl
nonselected (P ∷ ps) zero (S.inr tt) (S.inr tt) z Z φ neq = Empty.rec (neq refl)
side (nonselected (P ∷ ps) zero (S.inl u) v z Z φ neq) ()
side (nonselected (P ∷ ps) zero (S.inr tt) (S.inl v) z Z φ neq) ()
disk (nonselected (P ∷ ps) (suc s) (S.inl u) (S.inl v) z Z φ neq) = disk (nonselected ps (suc s) u v z Z φ (λ e → neq (cong S.inl e)))
side (nonselected (P ∷ ps) (suc s) (S.inl u) (S.inl v) z Z φ neq) = side (nonselected ps (suc s) u v z Z φ (λ e → neq (cong S.inl e)))
disk (nonselected (P ∷ ps) (suc s) (S.inr u) (S.inl v) z Z φ neq) d = refl
side (nonselected (P ∷ ps) (suc s) (S.inr u) (S.inl v) z Z φ neq) b = refl

disk (nonselected (P ∷ ps) (suc s) (S.inl u) (S.inr v) (z , p) Z φ neq) (inl d) = null (coordinate ps (suc s) u Z φ) (cell ps s v z d)
disk (nonselected (P ∷ ps) (suc s) (S.inl u) (S.inr v) (z , p) Z φ neq) (inr tt) = refl
disk (nonselected (P ∷ ps) (suc s) (S.inl u) (S.inr v) (z , p) Z φ neq) (push d i) j = null (coordinate ps (suc s) u Z φ) (cell ps s v z d) (j ∧ ~ i)
side (nonselected (P ∷ ps) (suc s) (S.inl u) (S.inr v) (z , p) Z φ neq) (inl d) = refl
side (nonselected (P ∷ ps) (suc s) (S.inl u) (S.inr v) (z , p) Z φ neq) (inr (inl b)) i = null (coordinate ps (suc s) u Z φ) (square (attachment ps s (v , z)) b i)
side (nonselected (P ∷ ps) (suc s) (S.inl u) (S.inr v) (z , p) Z φ neq) (inr (inr tt)) = refl
side (nonselected (P ∷ ps) (suc s) (S.inl u) (S.inr v) (z , p) Z φ neq) (inr (push b t)) i j = null (coordinate ps (suc s) u Z φ) (square (attachment ps s (v , z)) b i) (j ∧ ~ t)
side (nonselected (P ∷ ps) (suc s) (S.inl u) (S.inr v) (z , p) Z φ neq) (push b t) i = null (coordinate ps (suc s) u Z φ) (square (attachment ps s (v , z)) b (t ∧ i))

disk (nonselected (P ∷ ps) (suc s) (S.inr u) (S.inr v) (z , p) Z φ neq) (inl d) = refl
disk (nonselected (P ∷ ps) (suc s) (S.inr u) (S.inr v) (z , p) Z φ neq) (inr tt) = refl
disk (nonselected (P ∷ ps) (suc s) (S.inr u) (S.inr v) (z , p) Z φ neq) (push d t) i =
  disk (nonselected ps s u v z (Ω Z) (λ w → φ (w , p)) (λ e → neq (cong S.inr e))) d i t
side (nonselected (P ∷ ps) (suc s) (S.inr u) (S.inr v) (z , p) Z φ neq) (inl d) = refl
side (nonselected (P ∷ ps) (suc s) (S.inr u) (S.inr v) (z , p) Z φ neq) (inr (inl b)) = refl
side (nonselected (P ∷ ps) (suc s) (S.inr u) (S.inr v) (z , p) Z φ neq) (inr (inr tt)) = refl
side (nonselected (P ∷ ps) (suc s) (S.inr u) (S.inr v) (z , p) Z φ neq) (inr (push b t)) i j =
  side (nonselected ps s u v z (Ω Z) (λ w → φ (w , p)) (λ e → neq (cong S.inr e))) b i j t
side (nonselected (P ∷ ps) (suc s) (S.inr u) (S.inr v) (z , p) Z φ neq) (push b t) = refl

off-diagonal : (ps : Colors) (s : ℕ) (u v : Face ps s) (z : parameter ps s v) (Z : Pointed₀)
  (φ : parameter ps s u → typ (Loops s Z)) →
  (u ≡ v → ⊥) → At.restriction ps s u (v , z) Z φ ≡ const∙ _ _
off-diagonal ps s u v z Z φ neq = At.realize ps s u (v , z) Z φ (nonselected ps s u v z Z φ neq)
