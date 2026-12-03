{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.WangMiddleRestriction where

-- Restricting vertices to two separated gaps preserves the full cut
-- matrix on retained words. A path through an omitted interior vertex
-- has two rejected arrows, in every ordering, and contributes zero.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Bool.Base using (Bool; false)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing; map-Maybe)
open import Cubical.Data.Maybe.Properties using (module MaybePath)
open import Cubical.Data.Empty as Empty
open import Cubical.Data.List.Base using ([]; map)
import HopfInvariantOne.Algebra.IncreasingVertexGaps as I
import HopfInvariantOne.Algebra.EndpointCutRestriction as E
import HopfInvariantOne.Algebra.EndpointProbes as P
import HopfInvariantOne.Algebra.RejectedEndpointCuts as Bad
import HopfInvariantOne.Algebra.SparseEdgeResidues as R
import HopfInvariantOne.Algebra.SparseThirdFourthTable as T
import HopfInvariantOne.Algebra.WangExceptionalCutRows as Cut
import HopfInvariantOne.Algebra.WangMiddleFiniteCuts as F

private
  just-inj : {a b : ℕ} → just a ≡ just b → a ≡ b
  just-inj = MaybePath.encode _ _
  absurd : {a : ℕ} → nothing ≡ just a → ⊥
  absurd p = MaybePath.encode _ _ p .lower
  lift-inverse : (k x y : ℕ) → I.lower k x ≡ just y → I.raise k y ≡ x
  lift-inverse zero zero y p = Empty.rec (absurd p)
  lift-inverse zero (suc x) y p = cong suc (sym (just-inj p))
  lift-inverse (suc k) zero y p = cong (I.raise (suc k)) (sym (just-inj p))
  lift-inverse (suc k) (suc x) y p = choose (I.lower k x) refl p
    where
    choose : (v : Maybe ℕ) → I.lower k x ≡ v → map-Maybe suc v ≡ just y → I.raise (suc k) y ≡ suc x
    choose nothing e h = Empty.rec (absurd h)
    choose (just z) e h = cong (I.raise (suc k)) (sym (just-inj h)) ∙ cong suc (lift-inverse k x z e)

  gap-inverse : (k n x y : ℕ) → I.Gap.project k n x ≡ just y → I.Gap.embed k n y ≡ x
  gap-inverse k zero x y p = sym (just-inj p)
  gap-inverse k (suc n) x y p = choose (I.lower k x) refl p
    where
    choose : (v : Maybe ℕ) → I.lower k x ≡ v → I.bind v (I.Gap.project k n) ≡ just y → I.Gap.embed k (suc n) y ≡ x
    choose nothing e h = Empty.rec (absurd h)
    choose (just z) e h = cong (I.raise k) (gap-inverse k n z y h) ∙ lift-inverse k x z e

  raise-mono : (k x y : ℕ) → x ≤ y → I.raise k x ≤ I.raise k y
  raise-mono zero x y le = suc-≤-suc le
  raise-mono (suc k) zero y le = zero-≤
  raise-mono (suc k) (suc x) zero le = Empty.rec (¬-<-zero le)
  raise-mono (suc k) (suc x) (suc y) le = suc-≤-suc (raise-mono k x y (pred-≤-pred le))
  gap-mono : (k r x y : ℕ) → x ≤ y → I.Gap.embed k r x ≤ I.Gap.embed k r y
  gap-mono k zero x y le = le
  gap-mono k (suc r) x y le = raise-mono k _ _ (gap-mono k r x y le)
  right-empty : {A B : Type₀} (m : Maybe A) → E.pair? m (nothing {A = B}) ≡ nothing
  right-empty nothing = refl
  right-empty (just _) = refl

module Two (c n h m : ℕ) where
  emb : ℕ → ℕ
  emb = λ v → I.Gap.embed c n (I.Gap.embed h m v)
  proj : ℕ → Maybe ℕ
  proj = λ v → I.bind (I.Gap.project c n v) (I.Gap.project h m)
  section : (v : ℕ) → proj (emb v) ≡ just v
  section v = cong (λ z → I.bind z (I.Gap.project h m)) (I.Gap.retract c n (I.Gap.embed h m v)) ∙ I.Gap.retract h m v
  inverse : (x y : ℕ) → proj x ≡ just y → emb y ≡ x
  inverse x y z = choose (I.Gap.project c n x) refl z
    where
    choose : (v : Maybe ℕ) → I.Gap.project c n x ≡ v → I.bind v (I.Gap.project h m) ≡ just y → emb y ≡ x
    choose nothing p e = Empty.rec (absurd e)
    choose (just v) p e = cong (I.Gap.embed c n) (gap-inverse h m v y e) ∙ gap-inverse c n x v p

  private
    interval : (u v : ℕ) → I.prune proj (I.inside (emb u) (emb v)) ≡ I.inside u v
    interval u v = I.prune-bind (I.Gap.project c n) (I.Gap.project h m) (I.inside (emb u) (emb v))
      ∙ cong (I.prune (I.Gap.project h m)) (I.Gap.interval c n (I.Gap.embed h m u) (I.Gap.embed h m v)) ∙ I.Gap.interval h m u v
  module G = E.Along emb proj section interval
  module Reject = Bad.Along G.project
  monotone : (x y : ℕ) → x ≤ y → emb x ≤ emb y
  monotone x y v = gap-mono c n _ _ (gap-mono h m x y v)
  bound : {x y k : ℕ} → proj x ≡ just y → x < emb k → y < k
  bound {x} {y} {k} p v with y ≟ k
  ... | lt less = less
  ... | eq e = Empty.rec (<-irrefl (subst (_< emb k) (sym (inverse x y p) ∙ cong emb e) v))
  ... | gt more = Empty.rec (<-irrefl (≤<-trans (monotone k y (<-weaken more)) (subst (_< emb k) (sym (inverse x y p)) v)))

  measure : P.Four → R.Order → R.Triple E.Arrow → Bool
  measure q o w = P.parity (P.Pullback.apply G.project q) (E.cuts (Cut.asList (R.order o w)))
  retained : (q : P.Four) (o : R.Order) (small big : R.Triple E.Arrow) → T.map₃ G.embed small ≡ big →
    measure q o big ≡ P.parity (P.read q) (E.cuts (Cut.asList (R.order o small)))
  retained q o small big h = cong (λ w → P.parity (P.Pullback.apply G.project q) (E.cuts w)) (sym (cong Cut.asList
    (T.map-order G.embed o small ∙ cong (R.order o) h)))
    ∙ P.parity-cong (P.Pullback.computes G.project q) literal
    ∙ P.parity-prune (P.read q) (E.all? G.project) literal ∙ cong (P.parity (P.read q)) (G.theorem (Cut.asList (R.order o small)))

    where literal = E.cuts (map G.embed (Cut.asList (R.order o small)))

  private
    rejected : (o : R.Order) (x y z : E.Arrow) → G.project y ≡ nothing → G.project z ≡ nothing →
      Reject.Twice (Cut.asList (R.order o (x , y , z)))
    rejected R.abc x y z hy hz = Reject.later x (Reject.both y hy (Reject.at-head z [] hz))
    rejected R.acb x y z hy hz = Reject.later x (Reject.both z hz (Reject.at-head y [] hy))
    rejected R.bac x y z hy hz = Reject.both y hy (Reject.in-tail x (Reject.at-head z [] hz))
    rejected R.bca x y z hy hz = Reject.both y hy (Reject.at-head z _ hz)
    rejected R.cab x y z hy hz = Reject.both z hz (Reject.in-tail x (Reject.at-head y [] hy))
    rejected R.cba x y z hy hz = Reject.both z hz (Reject.at-head y _ hy)
    rejected' : (o : R.Order) (x y z : E.Arrow) → G.project x ≡ nothing → G.project z ≡ nothing →
      Reject.Twice (Cut.asList (R.order o (x , y , z)))
    rejected' R.abc x y z hx hz = Reject.both x hx (Reject.in-tail y (Reject.at-head z [] hz))
    rejected' R.acb x y z hx hz = Reject.both x hx (Reject.at-head z _ hz)
    rejected' R.bac x y z hx hz = Reject.later y (Reject.both x hx (Reject.at-head z [] hz))
    rejected' R.bca x y z hx hz = Reject.later y (Reject.both z hz (Reject.at-head x [] hx))
    rejected' R.cab x y z hx hz = Reject.both z hz (Reject.at-head x _ hx)
    rejected' R.cba x y z hx hz = Reject.both z hz (Reject.in-tail y (Reject.at-head x [] hx))
    omitted-end : (a u : ℕ) → proj u ≡ nothing → G.project (a , u) ≡ nothing
    omitted-end a u h = cong (E.pair? (proj a)) h ∙ right-empty (proj a)

  omit-left : (q : P.Four) (o : R.Order) (u k : ℕ) → proj u ≡ nothing → measure q o (F.left u k) ≡ false
  omit-left q o u k h = Reject.zero q (rejected o _ _ _ (omitted-end 1 u h) (cong (λ v → E.pair? v (proj k)) h))
  omit-right : (q : P.Four) (o : R.Order) (u k : ℕ) → proj u ≡ nothing → measure q o (F.right u k) ≡ false
  omit-right q o u k h = Reject.zero q (rejected' o _ _ _ (omitted-end 0 u h) (cong (λ v → E.pair? v (proj k)) h))
