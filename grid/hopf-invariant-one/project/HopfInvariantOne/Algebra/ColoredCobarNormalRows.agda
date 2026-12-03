{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ColoredCobarNormalRows where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; predℕ)
open import Cubical.Data.Nat.Properties using (isSetℕ; znots)
open import Cubical.Data.Nat.Order using (_<_; pred-≤-pred; ¬-<-zero)
import Cubical.Data.Empty as Empty
open import Cubical.Data.List.Base using (List)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
import Cubical.Data.Vec.Base as Vec
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import HopfInvariantOne.Algebra.ColoredCobarBundledRows using (In; first; later; raise; widen; unique)
import HopfInvariantOne.Algebra.ColoredCobarBundledGroups as Groups

present : ∀ {r m} → r < m → In zero m r
present {m = zero} p = Empty.rec (¬-<-zero p)
present {r = zero} {m = suc m} p = first refl
present {r = suc r} {m = suc m} p = later (raise (present (pred-≤-pred p)))
previous : ∀ {j n k} → In (suc j) n (suc k) → In j n k
previous (first p) = first (cong predℕ p)
previous (later i) = later (previous i)

module At (A : Type₀) (combine : A → A → List A) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) (m : ℕ) where
  module G = Groups.At A combine V twice m
  module F = G.F
  open AbGroupStr (V .snd) using (0g; _+_)
  at : ∀ {j n k} → F.Normal j n → In j n k → F.Q.N k
  at (v , vs) (first p) = subst F.Q.N p v
  at (v , vs) (later i) = at vs i
  assemble : ∀ j n → ((k : ℕ) → In j n k → F.Q.N k) → F.Normal j n
  assemble j zero f = tt
  assemble j (suc n) f = f j (first refl) , assemble (suc j) n (λ k i → f k (later i))
  beta : ∀ {j n k} f (i : In j n k) → at (assemble j n f) i ≡ f k i
  beta {j} f (first p) = J (λ k e → subst F.Q.N e (f j (first refl)) ≡ f k (first e)) (substRefl {B = F.Q.N} _) p
  beta f (later i) = beta (λ k t → f k (later t)) i
  eta : ∀ {j n} (v : F.Normal j n) → assemble j n (λ k i → at v i) ≡ v
  eta {n = zero} tt = refl
  eta {n = suc n} (v , vs) = ΣPathP (substRefl {B = F.Q.N} v , eta vs)

  Index = Σ[ k ∈ ℕ ] In zero m k × Vec.Vec A k
  view : F.Normal zero m → Index → V .fst
  view v (k , i , as) = at v i as
  restore : (Index → V .fst) → F.Normal zero m
  restore f = assemble zero m (λ k i as → f (k , i , as))
  private
    plus : ∀ {j n k} (a b : F.Normal j n) (i : In j n k) ts → at (G.addN j n a b) i ts ≡ at a i ts + at b i ts
    plus {j} (a , as) (b , bs) (first p) = J (λ k e → ∀ ts → subst F.Q.N e (λ t → a t + b t) ts ≡ subst F.Q.N e a ts + subst F.Q.N e b ts)
      (λ ts → cong (λ h → h ts) (substRefl {B = F.Q.N} _) ∙ sym (cong₂ _+_ (cong (λ h → h ts) (substRefl {B = F.Q.N} a)) (cong (λ h → h ts) (substRefl {B = F.Q.N} b)))) p
    plus (a , as) (b , bs) (later i) ts = plus as bs i ts
  rows : AbGroupEquiv (G.Normal zero m) (ΠAbGroup {X = Index} (λ _ → V))
  rows .fst = isoToEquiv (iso view restore (λ f → funExt (λ z → funExt⁻ (beta (λ k i as → f (k , i , as)) (z .snd .fst)) (z .snd .snd))) eta)
  rows .snd = makeIsGroupHom (λ a b → funExt (λ z → plus a b (z .snd .fst) (z .snd .snd)))

  private
    natural-step : ∀ {j k} (p : suc j ≡ suc k) v → subst F.Q.N p (F.Q.n-step v) ≡ F.Q.n-step (subst F.Q.N (cong predℕ p) v)
    natural-step {j} {k} p v = cong (λ e → subst F.Q.N e (F.Q.n-step v)) (isSetℕ _ _ p (cong suc (cong predℕ p)))
      ∙ J (λ k e → subst F.Q.N (cong suc e) (F.Q.n-step v) ≡ F.Q.n-step (subst F.Q.N e v))
        (substRefl {B = F.Q.N} _ ∙ sym (cong F.Q.n-step (substRefl {B = F.Q.N} v))) (cong predℕ p)
    adjacent : ∀ {j n k} (i : In (suc j) n (suc k)) v vs →
      at (F.dN (suc j) n (F.Q.n-step v) vs) i ≡ F.Q.n-step (at (v , vs) (widen (previous i)))
    adjacent (first p) v (a , as) = natural-step p v
    adjacent (later i) v (a , as) = adjacent i a as

  differential : ∀ {n r} (p : In zero n r) (q : In zero n (suc r)) c → at (F.dN zero n (λ _ → 0g) c) q ≡ F.Q.n-step (at c p)
  differential p (first e) c = Empty.rec (znots e)
  differential p (later i) (a , as) = adjacent i a as ∙ cong (λ h → F.Q.n-step (at (a , as) h)) (unique (widen (previous i)) p)
