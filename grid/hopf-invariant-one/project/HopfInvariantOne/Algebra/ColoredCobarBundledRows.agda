{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ColoredCobarBundledRows where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Properties using (isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ≤-trans; ≤-sucℕ; <-irrefl)
open import Cubical.Data.Empty using (rec)
open import Cubical.Data.List.Base using (List)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
import Cubical.Data.Vec.Base as Vec
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import HopfInvariantOne.Algebra.ColoredOrderedBlockComplex using (Cell; no-colors; skip; end; more)
import HopfInvariantOne.Algebra.ColoredCobarBundledGroups as Groups
import HopfInvariantOne.Algebra.ColoredCobarWordCoordinates as Words
import HopfInvariantOne.Algebra.ColoredCobarCofaceRestriction as Restrict

-- A positive slot count among the successive counts j,...,j+n-1.
data In : ℕ → ℕ → ℕ → Type₀ where
  first : ∀ {j n k} → j ≡ k → In j (suc n) k
  later : ∀ {j n k} → In (suc j) n k → In j (suc n) k

lower-bound : ∀ {j n k} → In j n k → j ≤ k
lower-bound {j} (first p) = subst (j ≤_) p ≤-refl
lower-bound (later i) = ≤-trans ≤-sucℕ (lower-bound i)
unique : ∀ {j n k} → isProp (In j n k)
unique (first p) (first q) = cong first (isSetℕ _ _ p q)
unique {j} (first p) (later q) = rec (<-irrefl (subst (suc j ≤_) (sym p) (lower-bound q)))
unique {j} (later p) (first q) = rec (<-irrefl (subst (suc j ≤_) (sym q) (lower-bound p)))
unique (later p) (later q) = cong later (unique p q)

widen : ∀ {j n k} → In j n k → In j (suc n) k
widen (first p) = first p
widen (later i) = later (widen i)
raise : ∀ {j n k} → In j n k → In (suc j) n (suc k)
raise (first p) = first (cong suc p)
raise (later i) = later (raise i)
inside : ∀ {m r} → Cell m (suc r) → In zero m r
inside (skip x) = widen (inside x)
inside {r = zero} (end x) = first refl
inside {r = suc r} (end x) = later (raise (inside x))
inside (more x) = widen (inside x)

module At (A : Type₀) (combine : A → A → List A) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) (m : ℕ) where
  module G = Groups.At A combine V twice m
  module F = G.F
  module W = Words.At A
  module R = Restrict.At A combine V twice m
  open AbGroupStr (V .snd) using (_+_)
  at : ∀ {j n k} → F.Colored j n → In j n k → F.Q.W m k
  at (v , vs) (first p) = subst (F.Q.W m) p v
  at (v , vs) (later i) = at vs i
  assemble : ∀ j n → ((k : ℕ) → In j n k → F.Q.W m k) → F.Colored j n
  assemble j zero f = tt
  assemble j (suc n) f = f j (first refl) , assemble (suc j) n (λ k i → f k (later i))
  beta : ∀ {j n k} f (i : In j n k) → at (assemble j n f) i ≡ f k i
  beta {j} f (first p) = J (λ k e → subst (F.Q.W m) e (f j (first refl)) ≡ f k (first e)) (substRefl {B = F.Q.W m} _) p
  beta f (later i) = beta (λ k t → f k (later t)) i
  eta : ∀ {j n} (v : F.Colored j n) → assemble j n (λ k i → at v i) ≡ v
  eta {n = zero} tt = refl
  eta {n = suc n} (v , vs) = ΣPathP (substRefl {B = F.Q.W m} v , eta vs)

  view : F.Colored zero m → W.BlockWord m → V .fst
  view c (k , x , ts) = at c (inside x) ts x
  from : (W.BlockWord m → V .fst) → F.Colored zero m
  from f = assemble zero m (λ k i ts x → f (k , x , ts))
  private
    sec : ∀ f → view (from f) ≡ f
    sec f = funExt λ where (k , x , ts) → cong (λ z → z ts x) (beta (λ k i ts x → f (k , x , ts)) (inside x))
    ret : ∀ c → from (view c) ≡ c
    ret c = cong (assemble zero m) (funExt (λ k → funExt (λ i → funExt (λ ts → funExt (λ x →
      cong (λ u → at c u ts x) (unique (inside x) i)))))) ∙ eta c
    plus : ∀ {j n k} (a b : F.Colored j n) (i : In j n k) ts x →
      at (F.addC j n a b) i ts x ≡ at a i ts x + at b i ts x
    plus {j} (a , as) (b , bs) (first p) = J (λ k e → ∀ ts x → subst (F.Q.W m) e (λ t y → a t y + b t y) ts x ≡ subst (F.Q.W m) e a ts x + subst (F.Q.W m) e b ts x)
      (λ ts x → cong (λ h → h ts x) (substRefl {B = F.Q.W m} _) ∙ sym (cong₂ _+_ (cong (λ h → h ts x) (substRefl {B = F.Q.W m} a)) (cong (λ h → h ts x) (substRefl {B = F.Q.W m} b)))) p
    plus (a , as) (b , bs) (later i) ts x = plus as bs i ts x
  rows : AbGroupEquiv (G.Colored zero m) (ΠAbGroup {X = W.BlockWord m} (λ _ → V))
  rows .fst = isoToEquiv (iso view from sec ret)
  rows .snd = makeIsGroupHom (λ a b → funExt λ where (k , x , ts) → plus a b (inside x) ts x)
  at-read : ∀ {j n k} f (i : In j n k) ts x → at (R.read j n f) i ts x ≡ R.S.G.pull f zero ts x
  at-read {j} f (first p) = J (λ k e → ∀ ts x → subst (F.Q.W m) e (R.read j 1 f .fst) ts x ≡ R.S.G.pull f zero ts x)
      (λ ts x → cong (λ h → h ts x) (substRefl {B = F.Q.W m} _)) p
  at-read f (later i) ts x = at-read f i ts x
