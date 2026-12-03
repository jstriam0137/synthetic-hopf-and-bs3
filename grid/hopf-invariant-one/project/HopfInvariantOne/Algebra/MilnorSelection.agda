{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MilnorSelection where

-- Every actual monomial selector preserves the intersection of the
-- counit-deletion kernels. The proof factors deletion through its
-- literal slot-reinsertion section and a diagonal erasure substitution.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (Bool; true; false; not)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sigma.Base using (_×_)
import Cubical.Data.FinData.Base as Fin
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorCodegeneracies as Deg
import HopfInvariantOne.Algebra.MilnorWordSubstitution as WS
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.PolynomialDiagonal as Diagonal

skip : {n : ℕ} → Fin.Fin (suc n) → Fin.Fin n → Fin.Fin (suc n)
skip Fin.zero s = Fin.suc s
skip {suc n} (Fin.suc j) Fin.zero = Fin.zero
skip {suc n} (Fin.suc j) (Fin.suc s) = Fin.suc (skip j s)

survives : {n : ℕ} → Fin.Fin (suc n) → Fin.Fin (suc n) → Bool
survives Fin.zero Fin.zero = false
survives Fin.zero (Fin.suc s) = true
survives (Fin.suc j) Fin.zero = true
survives {suc n} (Fin.suc j) (Fin.suc s) = survives j s

conditionalWord : {S : Type₀} → Bool → S → List S
conditionalWord false s = []
conditionalWord true s = s ∷ []

map-conditional : {S T : Type₀} (f : S → T) (b : Bool) (s : S)
  → WS.mapWord f (conditionalWord b s) ≡ conditionalWord b (f s)
map-conditional f false s = refl
map-conditional f true s = refl

skip-shift-map : {n : ℕ} (j : Fin.Fin (suc n)) (w : List (Fin.Fin n))
  → WS.mapWord (skip (Fin.suc j)) (WS.mapWord Fin.suc w)
    ≡ WS.mapWord Fin.suc (WS.mapWord (skip j) w)
skip-shift-map j [] = refl
skip-shift-map j (s ∷ w) = cong (Fin.suc (skip j s) ∷_) (skip-shift-map j w)

skip-delete : {n : ℕ} (j s : Fin.Fin (suc n))
  → WS.mapWord (skip j) (Deg.deleteWord j s) ≡ conditionalWord (survives j s) s
skip-delete Fin.zero Fin.zero = refl
skip-delete Fin.zero (Fin.suc s) = refl
skip-delete {suc n} (Fin.suc j) Fin.zero = refl
skip-delete {suc n} (Fin.suc j) (Fin.suc s) = skip-shift-map j (Deg.deleteWord j s)
  ∙ cong (WS.mapWord Fin.suc) (skip-delete j s)
  ∙ map-conditional Fin.suc (survives j s) s

delete-skip : {n : ℕ} (j : Fin.Fin (suc n)) (s : Fin.Fin n)
  → Deg.deleteWord j (skip j s) ≡ s ∷ []
delete-skip Fin.zero s = refl
delete-skip {suc n} (Fin.suc j) Fin.zero = refl
delete-skip {suc n} (Fin.suc j) (Fin.suc s) = cong (WS.mapWord Fin.suc) (delete-skip j s)

module Slot (n : ℕ) (j : Fin.Fin (suc n)) where
  module D = Diagonal.Construction (Fin.Fin (suc n) × ℕ)
  module E = D.Erasure (λ v → survives j (v .fst))
  module R = CommRingStr (Full.C (suc n) .snd)
  module T = CommRingStr (Full.C n .snd)

  reinsertWord : Fin.Fin n → List (Fin.Fin (suc n))
  reinsertWord s = skip j s ∷ []

  reinsert : CommRingHom (Full.C n) (Full.C (suc n))
  reinsert = WS.Substitution.hom reinsertWord

  delete-reinsert : (x : Full.C n .fst) → Deg.codegeneracy n j .fst (reinsert .fst x) ≡ x
  delete-reinsert x = WS.Composition.composition reinsertWord (Deg.deleteWord j) x
    ∙ WS.word-substitution-cong
        (λ s → WS.substituteWord (Deg.deleteWord j) (reinsertWord s))
        (λ s → s ∷ [])
        (λ s → WS.substitute-single (Deg.deleteWord j) (skip j s) ∙ delete-skip j s) x
    ∙ WS.identity (Fin.Fin n) x

  private
    conditional-value : (b : Bool) (s : Fin.Fin (suc n)) (k : ℕ)
      → WS.InSlots.wordValue (Fin.Fin (suc n)) (conditionalWord b s) (suc k)
        ≡ D.conditional b (CP.Polynomial.var (s , k))
    conditional-value false s k = refl
    conditional-value true s k = WS.InSlots.single-value (Fin.Fin (suc n)) s (suc k)

    generator-image : (s : Fin.Fin (suc n)) (k : ℕ)
      → reinsert .fst (Deg.codegeneracy n j .fst (CP.Polynomial.var (s , k)))
        ≡ E.hom .fst (CP.Polynomial.var (s , k))
    generator-image s k = WS.Substitution.word-image reinsertWord (Deg.deleteWord j s) (suc k)
      ∙ cong (λ w → WS.InSlots.wordValue (Fin.Fin (suc n)) w (suc k))
          (WS.substitute-singletons (skip j) (Deg.deleteWord j s) ∙ skip-delete j s)
      ∙ conditional-value (survives j s) s k

  reinsert-delete : (x : Full.C (suc n) .fst)
    → reinsert .fst (Deg.codegeneracy n j .fst x) ≡ E.hom .fst x
  reinsert-delete = CP.hom-agreement (reinsert ∘cr Deg.codegeneracy n j) E.hom
    (λ _ → refl) (λ { (s , k) → generator-image s k })

  deletion→erasure : (x : Full.C (suc n) .fst)
    → Deg.codegeneracy n j .fst x ≡ T.0r → E.hom .fst x ≡ R.0r
  deletion→erasure x killed = sym (reinsert-delete x)
    ∙ cong (reinsert .fst) killed ∙ IsCommRingHom.pres0 (reinsert .snd)

  erasure→deletion : (x : Full.C (suc n) .fst)
    → E.hom .fst x ≡ R.0r → Deg.codegeneracy n j .fst x ≡ T.0r
  erasure→deletion x killed = sym (delete-reinsert (Deg.codegeneracy n j .fst x))
    ∙ cong (Deg.codegeneracy n j .fst) (reinsert-delete x ∙ killed)
    ∙ IsCommRingHom.pres0 (Deg.codegeneracy n j .snd)

  selection-preserves-deletion : (keep : D.P.Monomial → Bool) (x : Full.C (suc n) .fst)
    → Deg.codegeneracy n j .fst x ≡ T.0r
    → Deg.codegeneracy n j .fst (D.S.select keep .fst x) ≡ T.0r
  selection-preserves-deletion keep x killed = erasure→deletion (D.S.select keep .fst x)
    (E.preserves-kernel keep x (deletion→erasure x killed))

module At (n : ℕ) where
  module D = Diagonal.Construction (Fin.Fin n × ℕ)
  module S = D.S
  module P = D.P
  module R = CommRingStr (Full.C n .snd)

preserves-normalized : (n : ℕ) (keep : At.P.Monomial n → Bool) (x : Full.C n .fst)
  → MN.Normalized n x → MN.Normalized n (At.S.select n keep .fst x)
preserves-normalized zero keep x normal ()
preserves-normalized (suc n) keep x normal j = Slot.selection-preserves-deletion n j keep x (normal j)

module Normalized (n : ℕ) where
  open At n

  select : (P.Monomial → Bool) → AbGroupHom (MN.N n) (MN.N n)
  select keep .fst x = S.select keep .fst (x .fst) ,
    funExt (preserves-normalized n keep (x .fst) (MN.normal n x))
  select keep .snd = makeIsGroupHom λ x y → kerGroup≡ (MN.Normalized.tests n)
    (IsGroupHom.pres· (S.select keep .snd) (x .fst) (y .fst))

  module Subset (keep : P.Monomial → Bool) where
    discard : AbGroupHom (MN.N n) (Full.A n)
    discard = compGroupHom (MN.include n) (S.select (λ m → not (keep m)))

    Group : AbGroup ℓ-zero
    Group = Group→AbGroup (kerGroup discard)
      (λ x y → kerGroup≡ discard (kerGroup≡ (MN.Normalized.tests n)
        (R.+Comm (x .fst .fst) (y .fst .fst))))

    inclusion : AbGroupHom Group (MN.N n)
    inclusion = fst , makeIsGroupHom (λ _ _ → refl)

    project : AbGroupHom (MN.N n) Group
    project .fst x = select keep .fst x , S.complement-annihilates keep (x .fst)
    project .snd = makeIsGroupHom λ x y → kerGroup≡ discard
      (IsGroupHom.pres· (select keep .snd) x y)

    fixed : (x : Group .fst) → select keep .fst (x .fst) ≡ x .fst
    fixed x = kerGroup≡ (MN.Normalized.tests n)
      (S.Subset.fixed keep (x .fst .fst , x .snd))

    retract : (x : Group .fst) → project .fst (inclusion .fst x) ≡ x
    retract x = kerGroup≡ discard (fixed x)
