{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MilnorNormalizedMultiplication where

-- Counit deletion belongs to exactly one ordered tensor block.
-- Thus concatenation preserves the intersection of counit kernels.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring.Properties using (module RingTheory)
open import Cubical.Algebra.AbGroup.Base using (AbGroupHom; AbGroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.MilnorPolynomial as M
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorConcatenation as Concat
import HopfInvariantOne.Algebra.MilnorMultiplication as Mul
import HopfInvariantOne.Algebra.MilnorCodegeneracies as Deg
import HopfInvariantOne.Algebra.MilnorWordSubstitution as WS
import HopfInvariantOne.Algebra.MilnorNormalized as MN

open Concat using (left; right; leftHom; rightHom; concatenate)

split-slot : (n m : ℕ) (j : F.Fin (n +ℕ m))
  → (Σ[ i ∈ F.Fin n ] j ≡ left n m i) ⊎ (Σ[ i ∈ F.Fin m ] j ≡ right n m i)
split-slot zero m j = inr (j , refl)
split-slot (suc n) m F.zero = inl (F.zero , refl)
split-slot (suc n) m (F.suc j) with split-slot n m j
... | inl (i , path) = inl (F.suc i , cong F.suc path)
... | inr (i , path) = inr (i , cong F.suc path)

map-compose : {S T U : Type₀} (f : S → T) (g : T → U) (w : List S)
  → WS.mapWord g (WS.mapWord f w) ≡ WS.mapWord (λ s → g (f s)) w
map-compose f g [] = refl
map-compose f g (s ∷ w) = cong (g (f s) ∷_) (map-compose f g w)

left-map-shift : (n m : ℕ) (w : List (F.Fin n))
  → WS.mapWord F.suc (WS.mapWord (left n m) w)
    ≡ WS.mapWord (left (suc n) m) (WS.mapWord F.suc w)
left-map-shift n m w = map-compose (left n m) F.suc w
  ∙ sym (map-compose F.suc (left (suc n) m) w)

delete-left-word : (n m : ℕ) (j s : F.Fin (suc n))
  → Deg.deleteWord (left (suc n) m j) (left (suc n) m s)
    ≡ WS.mapWord (left n m) (Deg.deleteWord j s)
delete-left-word zero m F.zero F.zero = refl
delete-left-word (suc n) m F.zero F.zero = refl
delete-left-word (suc n) m F.zero (F.suc s) = refl
delete-left-word (suc n) m (F.suc j) F.zero = refl
delete-left-word (suc n) m (F.suc j) (F.suc s) =
  cong (WS.mapWord F.suc) (delete-left-word n m j s)
  ∙ left-map-shift n m (Deg.deleteWord j s)

-- The codomain after deleting a right slot has n+(m+1) slots; this
-- explicit embedding retains the original n+1 left slots in order.
after-right : (n m : ℕ) → F.Fin m → F.Fin (n +ℕ suc m)
after-right zero m s = F.suc s
after-right (suc n) m s = F.suc (after-right n m s)

delete-right-word : (n m : ℕ) (j s : F.Fin (suc m))
  → Deg.deleteWord (right (suc n) (suc m) j) (right (suc n) (suc m) s)
    ≡ WS.mapWord (after-right n m) (Deg.deleteWord j s)
delete-right-word zero m j s = refl
delete-right-word (suc n) m j s =
  cong (WS.mapWord F.suc) (delete-right-word n m j s)
  ∙ map-compose (after-right n m) F.suc (Deg.deleteWord j s)

rename-is-word : {S T : Type₀} (ren : S → T) (p : M.TensorRing S .fst)
  → M.renameSlots ren .fst p ≡ WS.Substitution.hom (λ s → ren s ∷ []) .fst p
rename-is-word {T = T} ren = CP.hom-agreement (M.renameSlots ren)
  (WS.Substitution.hom (λ s → ren s ∷ [])) (λ _ → refl)
  (λ { (s , k) → sym (WS.InSlots.single-value T (ren s) (suc k)) })

rename-word-image : {S T : Type₀} (ren : S → T) (w : List S) (k : ℕ)
  → M.renameSlots ren .fst (WS.InSlots.wordValue S w k)
    ≡ WS.InSlots.wordValue T (WS.mapWord ren w) k
rename-word-image {S} {T} ren w k = rename-is-word ren (WS.InSlots.wordValue S w k)
  ∙ WS.Substitution.word-image (λ s → ren s ∷ []) w k
  ∙ cong (λ z → WS.InSlots.wordValue T z k) (WS.substitute-singletons ren w)

left-deletion-map : (n m : ℕ) (j : F.Fin (suc n)) (a : Full.C (suc n) .fst)
  → Deg.codegeneracy (n +ℕ m) (left (suc n) m j) .fst (leftHom (suc n) m .fst a)
    ≡ leftHom n m .fst (Deg.codegeneracy n j .fst a)
left-deletion-map n m j = CP.hom-agreement
  (Deg.codegeneracy (n +ℕ m) (left (suc n) m j) ∘cr leftHom (suc n) m)
  (leftHom n m ∘cr Deg.codegeneracy n j) (λ _ → refl)
  (λ { (s , k) → WS.Substitution.ξ-image (Deg.deleteWord (left (suc n) m j))
      (left (suc n) m s) (suc k)
    ∙ cong (λ w → WS.InSlots.wordValue (F.Fin (n +ℕ m)) w (suc k)) (delete-left-word n m j s)
    ∙ sym (rename-word-image (left n m) (Deg.deleteWord j s) (suc k))
    ∙ cong (leftHom n m .fst) (sym (WS.Substitution.ξ-image (Deg.deleteWord j) s (suc k))) })

right-deletion-map : (n m : ℕ) (j : F.Fin (suc m)) (b : Full.C (suc m) .fst)
  → Deg.codegeneracy (n +ℕ suc m) (right (suc n) (suc m) j) .fst (rightHom (suc n) (suc m) .fst b)
    ≡ M.renameSlots (after-right n m) .fst (Deg.codegeneracy m j .fst b)
right-deletion-map n m j = CP.hom-agreement
  (Deg.codegeneracy (n +ℕ suc m) (right (suc n) (suc m) j) ∘cr rightHom (suc n) (suc m))
  (M.renameSlots (after-right n m) ∘cr Deg.codegeneracy m j) (λ _ → refl)
  (λ { (s , k) → WS.Substitution.ξ-image (Deg.deleteWord (right (suc n) (suc m) j))
      (right (suc n) (suc m) s) (suc k)
    ∙ cong (λ w → WS.InSlots.wordValue (F.Fin (n +ℕ suc m)) w (suc k)) (delete-right-word n m j s)
    ∙ sym (rename-word-image (after-right n m) (Deg.deleteWord j s) (suc k))
    ∙ cong (M.renameSlots (after-right n m) .fst)
        (sym (WS.Substitution.ξ-image (Deg.deleteWord j) s (suc k))) })

left-annihilation : (n m : ℕ) (a : Full.C (suc n) .fst) (b : Full.C m .fst)
  → MN.Normalized (suc n) a → (j : F.Fin (suc n))
  → Deg.codegeneracy (n +ℕ m) (left (suc n) m j) .fst (concatenate (suc n) m a b)
    ≡ CommRingStr.0r (Full.C (n +ℕ m) .snd)
left-annihilation n m a b normal j = IsCommRingHom.pres· (deletion .snd)
    (leftHom (suc n) m .fst a) (rightHom (suc n) m .fst b)
  ∙ cong (_· deletion .fst (rightHom (suc n) m .fst b))
      (left-deletion-map n m j a ∙ cong (leftHom n m .fst) (normal j)
       ∙ IsCommRingHom.pres0 (leftHom n m .snd))
  ∙ RingTheory.0LeftAnnihilates (CommRing→Ring (Full.C (n +ℕ m)))
      (deletion .fst (rightHom (suc n) m .fst b))
  where
  open CommRingStr (Full.C (n +ℕ m) .snd)
  deletion = Deg.codegeneracy (n +ℕ m) (left (suc n) m j)

right-annihilation : (n m : ℕ) (a : Full.C (suc n) .fst) (b : Full.C m .fst)
  → MN.Normalized m b → (j : F.Fin m)
  → Deg.codegeneracy (n +ℕ m) (right (suc n) m j) .fst (concatenate (suc n) m a b)
    ≡ CommRingStr.0r (Full.C (n +ℕ m) .snd)
right-annihilation n zero a b normal ()
right-annihilation n (suc m) a b normal j = IsCommRingHom.pres· (deletion .snd)
    (leftHom (suc n) (suc m) .fst a) (rightHom (suc n) (suc m) .fst b)
  ∙ cong (deletion .fst (leftHom (suc n) (suc m) .fst a) ·_)
      (right-deletion-map n m j b ∙ cong (M.renameSlots (after-right n m) .fst) (normal j)
       ∙ IsCommRingHom.pres0 (M.renameSlots (after-right n m) .snd))
  ∙ RingTheory.0RightAnnihilates (CommRing→Ring (Full.C (n +ℕ suc m)))
      (deletion .fst (leftHom (suc n) (suc m) .fst a))
  where
  open CommRingStr (Full.C (n +ℕ suc m) .snd)
  deletion = Deg.codegeneracy (n +ℕ suc m) (right (suc n) (suc m) j)

preserves-normalized : (n m : ℕ) (a : Full.C n .fst) (b : Full.C m .fst)
  → MN.Normalized n a → MN.Normalized m b → MN.Normalized (n +ℕ m) (concatenate n m a b)
preserves-normalized zero zero a b normalA normalB ()
preserves-normalized zero (suc m) a b normalA normalB j =
  IsCommRingHom.pres· (Deg.codegeneracy m j .snd)
    (leftHom zero (suc m) .fst a) (rightHom zero (suc m) .fst b)
  ∙ cong (Deg.codegeneracy m j .fst (leftHom zero (suc m) .fst a) ·_)
      (cong (Deg.codegeneracy m j .fst) (Mul.rename-id (suc m) b) ∙ normalB j)
  ∙ RingTheory.0RightAnnihilates (CommRing→Ring (Full.C m))
      (Deg.codegeneracy m j .fst (leftHom zero (suc m) .fst a))
  where open CommRingStr (Full.C m .snd)
preserves-normalized (suc n) m a b normalA normalB j with split-slot (suc n) m j
... | inl (i , path) =
  cong (λ z → Deg.codegeneracy (n +ℕ m) z .fst (concatenate (suc n) m a b)) path
  ∙ left-annihilation n m a b normalA i
... | inr (i , path) =
  cong (λ z → Deg.codegeneracy (n +ℕ m) z .fst (concatenate (suc n) m a b)) path
  ∙ right-annihilation n m a b normalB i

product : (n m : ℕ) → MN.N n .fst → MN.N m .fst → MN.N (n +ℕ m) .fst
product n m a b = concatenate n m (a .fst) (b .fst) ,
  funExt (preserves-normalized n m (a .fst) (b .fst) (MN.normal n a) (MN.normal m b))

leftLinear : (n m : ℕ) (b : MN.N m .fst) → AbGroupHom (MN.N n) (MN.N (n +ℕ m))
leftLinear n m b .fst a = product n m a b
leftLinear n m b .snd = makeIsGroupHom λ a a' → kerGroup≡ (MN.Normalized.tests (n +ℕ m))
  (IsGroupHom.pres· (Concat.leftLinear n m (b .fst) .snd) (a .fst) (a' .fst))

rightFullLinear : (n m : ℕ) (a : Full.C n .fst) → AbGroupHom (Full.A m) (Full.A (n +ℕ m))
rightFullLinear n m a .fst b = concatenate n m a b
rightFullLinear n m a .snd = makeIsGroupHom λ b b' →
  cong (leftHom n m .fst a ·_) (IsCommRingHom.pres+ (rightHom n m .snd) b b')
  ∙ ·DistR+ (leftHom n m .fst a) (rightHom n m .fst b) (rightHom n m .fst b')
  where open CommRingStr (Full.C (n +ℕ m) .snd)

rightLinear : (n m : ℕ) (a : MN.N n .fst) → AbGroupHom (MN.N m) (MN.N (n +ℕ m))
rightLinear n m a .fst b = product n m a b
rightLinear n m a .snd = makeIsGroupHom λ b b' → kerGroup≡ (MN.Normalized.tests (n +ℕ m))
  (IsGroupHom.pres· (rightFullLinear n m (a .fst) .snd) (b .fst) (b' .fst))

product-closed : (n m : ℕ) (a : MN.N n .fst) (b : MN.N m .fst)
  → MN.d n .fst a ≡ AbGroupStr.0g (MN.N (suc n) .snd)
  → MN.d m .fst b ≡ AbGroupStr.0g (MN.N (suc m) .snd)
  → MN.d (n +ℕ m) .fst (product n m a b) ≡ AbGroupStr.0g (MN.N (suc (n +ℕ m)) .snd)
product-closed n m a b da db = kerGroup≡ (MN.Normalized.tests (suc (n +ℕ m)))
  (Concat.concatenation-Leibniz n m (a .fst) (b .fst)
   ∙ cong₂ _+_
      (cong (λ z → concatenate (suc n) m z (b .fst)) (cong fst da)
       ∙ IsGroupHom.pres1 (Concat.leftLinear (suc n) m (b .fst) .snd))
      (cong (Concat.concatenateRightSuc n m (a .fst)) (cong fst db)
       ∙ IsGroupHom.pres1 (Concat.rightSucLinear n m (a .fst) .snd))
   ∙ +IdR 0r)
  where open CommRingStr (Full.C (suc (n +ℕ m)) .snd)

transport-fst : {n m : ℕ} (p : n ≡ m) (x : MN.N n .fst)
  → (subst (λ k → MN.N k .fst) p x) .fst ≡ subst (λ k → Full.C k .fst) p (x .fst)
transport-fst {n} p = J
  (λ m p → (x : MN.N n .fst) → (subst (λ k → MN.N k .fst) p x) .fst
    ≡ subst (λ k → Full.C k .fst) p (x .fst))
  (λ x → cong fst (substRefl {B = λ k → MN.N k .fst} x)
    ∙ sym (substRefl {B = λ k → Full.C k .fst} (x .fst))) p

productRightSuc : (n m : ℕ) → MN.N n .fst → MN.N (suc m) .fst → MN.N (suc (n +ℕ m)) .fst
productRightSuc n m a b = subst (λ k → MN.N k .fst) (Nat.+-suc n m) (product n (suc m) a b)

productRightSuc-image : (n m : ℕ) (a : MN.N n .fst) (b : MN.N (suc m) .fst)
  → productRightSuc n m a b .fst ≡ Concat.concatenateRightSuc n m (a .fst) (b .fst)
productRightSuc-image n m a b = transport-fst (Nat.+-suc n m) (product n (suc m) a b)
  ∙ sym (Mul.reindex-is-transport (Nat.+-suc n m) (concatenate n (suc m) (a .fst) (b .fst)))
  ∙ Mul.right-successor-concatenation n m (a .fst) (b .fst)

rightSucLinear : (n m : ℕ) (a : MN.N n .fst)
  → AbGroupHom (MN.N (suc m)) (MN.N (suc (n +ℕ m)))
rightSucLinear n m a .fst b = productRightSuc n m a b
rightSucLinear n m a .snd = makeIsGroupHom λ b b' →
  kerGroup≡ (MN.Normalized.tests (suc (n +ℕ m)))
    (productRightSuc-image n m a (AbGroupStr._+_ (MN.N (suc m) .snd) b b')
     ∙ IsGroupHom.pres· (Concat.rightSucLinear n m (a .fst) .snd) (b .fst) (b' .fst)
     ∙ sym (cong₂ (CommRingStr._+_ (Full.C (suc (n +ℕ m)) .snd))
       (productRightSuc-image n m a b) (productRightSuc-image n m a b')))

normalized-Leibniz : (n m : ℕ) (a : MN.N n .fst) (b : MN.N m .fst)
  → MN.d (n +ℕ m) .fst (product n m a b)
    ≡ AbGroupStr._+_ (MN.N (suc (n +ℕ m)) .snd)
      (product (suc n) m (MN.d n .fst a) b)
      (productRightSuc n m a (MN.d m .fst b))
normalized-Leibniz n m a b = kerGroup≡ (MN.Normalized.tests (suc (n +ℕ m)))
  (Concat.concatenation-Leibniz n m (a .fst) (b .fst)
   ∙ cong (CommRingStr._+_ (Full.C (suc (n +ℕ m)) .snd)
       (concatenate (suc n) m (Full.d n .fst (a .fst)) (b .fst)))
       (sym (productRightSuc-image n m a (MN.d m .fst b))))

with-right-cocycle : (n m : ℕ) (a : MN.N n .fst) (b : MN.N m .fst)
  → MN.d m .fst b ≡ AbGroupStr.0g (MN.N (suc m) .snd)
  → MN.d (n +ℕ m) .fst (product n m a b) ≡ product (suc n) m (MN.d n .fst a) b
with-right-cocycle n m a b db = normalized-Leibniz n m a b
  ∙ cong (AbGroupStr._+_ (MN.N (suc (n +ℕ m)) .snd) (product (suc n) m (MN.d n .fst a) b))
      (cong (productRightSuc n m a) db ∙ IsGroupHom.pres1 (rightSucLinear n m a .snd))
  ∙ AbGroupStr.+IdR (MN.N (suc (n +ℕ m)) .snd) _

with-left-cocycle : (n m : ℕ) (a : MN.N n .fst) (b : MN.N m .fst)
  → MN.d n .fst a ≡ AbGroupStr.0g (MN.N (suc n) .snd)
  → MN.d (n +ℕ m) .fst (product n m a b) ≡ productRightSuc n m a (MN.d m .fst b)
with-left-cocycle n m a b da = normalized-Leibniz n m a b
  ∙ cong (λ z → AbGroupStr._+_ (MN.N (suc (n +ℕ m)) .snd) z (productRightSuc n m a (MN.d m .fst b)))
      (cong (λ z → product (suc n) m z b) da ∙ IsGroupHom.pres1 (leftLinear (suc n) m b .snd))
  ∙ AbGroupStr.+IdL (MN.N (suc (n +ℕ m)) .snd) _
