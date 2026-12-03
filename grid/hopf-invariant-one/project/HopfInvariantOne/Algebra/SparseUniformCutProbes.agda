{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SparseUniformCutProbes where

-- At j=5+r all eleven row probes distinguish their own canonical
-- source from the other twelve, in every order. The r forgotten
-- vertices may be arbitrarily many. The repeated-square source with
-- an omitted endpoint is handled separately, since any one cut still
-- leaves an invalid occurrence.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.List.Base using ([]; _∷_; map)
open import Cubical.Data.Maybe.Base using (just; nothing)
open import Cubical.Data.Bool.Base using (false)
import HopfInvariantOne.Algebra.IncreasingVertexGaps as I
import HopfInvariantOne.Algebra.EndpointCutRestriction as E
import HopfInvariantOne.Algebra.EndpointProbes as P
import HopfInvariantOne.Algebra.RejectedEndpointCuts as Bad
import HopfInvariantOne.Algebra.SparseEdgeResidues as R
import HopfInvariantOne.Algebra.SparseThirdFourthTable as T
import HopfInvariantOne.Algebra.SparseFiniteCutProbes as F

private
  Regular : T.Vertex → Type₀
  Regular T.prev = ⊥
  Regular _ = Unit
  Active : T.Label → Type₀
  Active T.square = ⊥
  Active _ = Unit
  step : (r : ℕ) (v : T.Vertex) → Regular v → I.raise 5 (T.Construction.embed r v) ≡ T.Construction.embed (suc r) v
  step r T.v0 h = refl
  step r T.v1 h = refl
  step r T.v2 h = refl
  step r T.v3 h = refl
  step r T.v4 h = refl
  step r T.prev ()
  step r T.power h = refl
  step r T.after h = refl
  step r T.next h = refl
  vertex : (r : ℕ) (v : T.Vertex) → Regular v → I.Gap.embed 5 r (T.Construction.embed 0 v) ≡ T.Construction.embed r v
  vertex zero v h = refl
  vertex (suc r) v h = cong (I.raise 5) (vertex r v h) ∙ step r v h
  arr : (r : ℕ) (a b : T.Vertex) → Regular a → Regular b →
    E.Gap.embed 5 r (T.Construction.realize 0 (a , b)) ≡ T.Construction.realize r (a , b)
  arr r a b ha hb = cong₂ _,_ (vertex r a ha) (vertex r b hb)
  three : {A : Type₀} {a b c x y z : A} → a ≡ x → b ≡ y → c ≡ z → (a , b , c) ≡ (x , y , z)
  three p q h i = p i , q i , h i
  cand : (r : ℕ) (l : T.Label) → Active l →
    T.map₃ (E.Gap.embed 5 r) (T.Construction.candidate 0 l) ≡ T.Construction.candidate r l
  cand r T.square ()
  cand r T.neighbours h = three (arr r T.v0 T.v1 tt tt) (arr r T.power T.after tt tt) (arr r T.after T.next tt tt)
  cand r T.odds h = three (arr r T.v0 T.v2 tt tt) (arr r T.v0 T.power tt tt) (arr r T.v0 T.after tt tt)
  cand r T.l₁ h = three (arr r T.v0 T.v3 tt tt) (arr r T.v1 T.power tt tt) (arr r T.v2 T.after tt tt)
  cand r T.l₂ h = three (arr r T.v0 T.v3 tt tt) (arr r T.v1 T.after tt tt) (arr r T.v2 T.power tt tt)
  cand r T.l₃ h = three (arr r T.v0 T.power tt tt) (arr r T.v1 T.v3 tt tt) (arr r T.v2 T.after tt tt)
  cand r T.l₄ h = three (arr r T.v0 T.power tt tt) (arr r T.v1 T.after tt tt) (arr r T.v2 T.v3 tt tt)
  cand r T.l₅ h = three (arr r T.v0 T.after tt tt) (arr r T.v1 T.v3 tt tt) (arr r T.v2 T.power tt tt)
  cand r T.l₆ h = three (arr r T.v0 T.after tt tt) (arr r T.v1 T.power tt tt) (arr r T.v2 T.v3 tt tt)
  cand r T.m₁ h = three (arr r T.v0 T.v2 tt tt) (arr r T.v1 T.after tt tt) (arr r T.power T.after tt tt)
  cand r T.m₂ h = three (arr r T.v0 T.after tt tt) (arr r T.v1 T.v2 tt tt) (arr r T.power T.after tt tt)
  cand r T.t₁ h = three (arr r T.v0 T.v2 tt tt) (arr r T.v1 T.power tt tt) (arr r T.after T.next tt tt)
  cand r T.t₂ h = three (arr r T.v0 T.power tt tt) (arr r T.v1 T.v2 tt tt) (arr r T.after T.next tt tt)

  map3-list : {A B : Type₀} (f : A → B) (w : R.Triple A) → map f (F.triple w) ≡ F.triple (T.map₃ f w)
  map3-list f w = refl
  list-cand : (r : ℕ) (o : R.Order) (l : T.Label) → Active l →
    map (E.Gap.embed 5 r) (F.word o l) ≡ F.triple (R.order o (T.Construction.candidate r l))
  list-cand r o l h = map3-list (E.Gap.embed 5 r) (R.order o (T.Construction.candidate 0 l))
    ∙ cong F.triple (T.map-order (E.Gap.embed 5 r) o (T.Construction.candidate 0 l)
      ∙ cong (R.order o) (cand r l h))
  id-list : (w : E.Word) → map (E.Gap.embed 5 0) w ≡ w
  id-list [] = refl
  id-list (x ∷ l) = cong (x ∷_) (id-list l)
  prev-gone : (r : ℕ) → I.Gap.project 5 (suc r) (5 + r) ≡ nothing
  prev-gone zero = refl
  prev-gone (suc r) = prev-gone r
  prev-edge : (r : ℕ) → E.Gap.project 5 (suc r) (T.Construction.realize (suc r) (T.prev , T.after)) ≡ nothing
  prev-edge r = cong (λ z → E.pair? z (I.Gap.project 5 (suc r) (T.Construction.embed (suc r) T.after))) (prev-gone r)
  square-rejected : (r : ℕ) (o : R.Order) →
    Bad.Along.Twice (E.Gap.project 5 (suc r)) (F.triple (R.order o (T.Construction.candidate (suc r) T.square)))
  square-rejected r R.abc = Bad.Along.later _ (Bad.Along.both _ (prev-edge r) (Bad.Along.at-head _ [] (prev-edge r)))
  square-rejected r R.acb = Bad.Along.later _ (Bad.Along.both _ (prev-edge r) (Bad.Along.at-head _ [] (prev-edge r)))
  square-rejected r R.bac = Bad.Along.both _ (prev-edge r) (Bad.Along.in-tail _ (Bad.Along.at-head _ [] (prev-edge r)))
  square-rejected r R.bca = Bad.Along.both _ (prev-edge r) (Bad.Along.at-head _ _ (prev-edge r))
  square-rejected r R.cab = Bad.Along.both _ (prev-edge r) (Bad.Along.in-tail _ (Bad.Along.at-head _ [] (prev-edge r)))
  square-rejected r R.cba = Bad.Along.both _ (prev-edge r) (Bad.Along.at-head _ _ (prev-edge r))
  square-column : (q : F.Probe) → F.match q T.square ≡ false
  square-column F.qO = refl
  square-column F.qL₁ = refl
  square-column F.qL₂ = refl
  square-column F.qL₃ = refl
  square-column F.qL₄ = refl
  square-column F.qL₅ = refl
  square-column F.qL₆ = refl
  square-column F.qM₁ = refl
  square-column F.qM₂ = refl
  square-column F.qT₁ = refl
  square-column F.qT₂ = refl

module Construction (r : ℕ) where
  module G = E.Gap 5 r
  read = P.Pullback.apply G.project
  entry : F.Probe → T.Label → R.Order → Cubical.Data.Bool.Base.Bool
  entry q l o = P.parity (read (F.row q)) (E.cuts (F.triple (R.order o (T.Construction.candidate r l))))
  private
    regular : (q : F.Probe) (l : T.Label) (o : R.Order) → Active l → entry q l o ≡ F.match q l
    regular q l o h = cong (λ w → P.parity (read (F.row q)) (E.cuts w)) (sym (list-cand r o l h))
      ∙ P.Restrict.matrix 5 r (F.row q) (F.word o l) ∙ F.identity-minor q l o
  minor : (q : F.Probe) (l : T.Label) (o : R.Order) → entry q l o ≡ F.match q l
  minor q T.square o = sq r q o
    where
    sq : (s : ℕ) (q : F.Probe) (o : R.Order)
      → P.parity (P.Pullback.apply (E.Gap.project 5 s) (F.row q))
          (E.cuts (F.triple (R.order o (T.Construction.candidate s T.square)))) ≡ F.match q T.square
    sq zero q o = cong (λ w → P.parity (P.Pullback.apply (E.Gap.project 5 0) (F.row q)) (E.cuts w)) (sym (id-list (F.word o T.square)))
      ∙ P.Restrict.matrix 5 0 (F.row q) (F.word o T.square) ∙ F.identity-minor q T.square o
    sq (suc s) q o = Bad.Along.zero (E.Gap.project 5 (suc s)) (F.row q) (square-rejected s o) ∙ sym (square-column q)
  minor q T.neighbours o = regular q T.neighbours o tt
  minor q T.odds o = regular q T.odds o tt
  minor q T.l₁ o = regular q T.l₁ o tt
  minor q T.l₂ o = regular q T.l₂ o tt
  minor q T.l₃ o = regular q T.l₃ o tt
  minor q T.l₄ o = regular q T.l₄ o tt
  minor q T.l₅ o = regular q T.l₅ o tt
  minor q T.l₆ o = regular q T.l₆ o tt
  minor q T.m₁ o = regular q T.m₁ o tt
  minor q T.m₂ o = regular q T.m₂ o tt
  minor q T.t₁ o = regular q T.t₁ o tt
  minor q T.t₂ o = regular q T.t₂ o tt
