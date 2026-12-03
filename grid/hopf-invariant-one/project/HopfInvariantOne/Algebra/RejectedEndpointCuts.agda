{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.RejectedEndpointCuts where

-- If two occurrences are rejected by the vertex restriction, every
-- single-edge cut retains at least one of them and has zero image.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; map)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing; map-Maybe)
open import Cubical.Data.Bool.Base using (false)
import HopfInvariantOne.Algebra.IncreasingVertexGaps as I
import HopfInvariantOne.Algebra.EndpointCutRestriction as E
import HopfInvariantOne.Algebra.EndpointProbes as P

private
  discard : {A B : Type₀} {f : A → Maybe B} → ((a : A) → f a ≡ nothing) → (l : List A) → I.prune f l ≡ []
  discard h [] = refl
  discard h (a ∷ l) = cong₂ I.put (h a) (discard h l)

module Along (p : E.Arrow → Maybe E.Arrow) where
  f = E.all? p
  data Once : E.Word → Type₀ where
    at-head : (x : E.Arrow) (l : E.Word) → p x ≡ nothing → Once (x ∷ l)
    in-tail : (x : E.Arrow) {l : E.Word} → Once l → Once (x ∷ l)
  data Twice : E.Word → Type₀ where
    both : (x : E.Arrow) {l : E.Word} → p x ≡ nothing → Once l → Twice (x ∷ l)
    later : (x : E.Arrow) {l : E.Word} → Twice l → Twice (x ∷ l)
  once : {w : E.Word} → Twice w → Once w
  once (both x {l} h _) = at-head x l h
  once (later x h) = in-tail x (once h)
  private
    prefix : {A : Type₀} (z : Maybe A) → E.cons? z nothing ≡ nothing
    prefix nothing = refl
    prefix (just a) = refl
    goes : {w : E.Word} → Once w → f w ≡ nothing
    goes (at-head x l h) = cong (λ v → E.cons? v (f l)) h
    goes (in-tail x h) = cong (E.cons? (p x)) (goes h) ∙ prefix (p x)
    vanish-head : (a b : ℕ) (w : E.Word) → Once w →
      I.prune f (map (E.fragments a b w) (I.inside a b)) ≡ []
    vanish-head a b w h = I.prune-map f (E.fragments a b w) (I.inside a b) ∙ discard (λ c → goes (in-tail (c , b) (in-tail (a , c) h))) (I.inside a b)
    chain : (v : Maybe E.Arrow) (m : Maybe E.Word) → E.cons? v m ≡ I.bind m (λ w → E.cons? v (just w))
    chain v nothing = prefix v
    chain v (just w) = refl
    vanish-tail : (x : E.Arrow) (l : List E.Word) → I.prune f l ≡ [] → I.prune f (map (x ∷_) l) ≡ []
    vanish-tail x l h = I.prune-map f (x ∷_) l ∙ I.prune-cong (λ z → chain (p x) (f z)) l
      ∙ I.prune-bind f (λ w → E.cons? (p x) (just w)) l ∙ cong (I.prune (λ w → E.cons? (p x) (just w))) h

  theorem : {w : E.Word} → Twice w → I.prune f (E.cuts w) ≡ []
  theorem (both (a , b) {w} h q) = I.prune-append f heads tails ∙ cong₂ _++_ (vanish-head a b w q)
    (I.prune-map f ((a , b) ∷_) (E.cuts w) ∙ discard (λ z → goes (at-head (a , b) z h)) (E.cuts w))
    where heads = map (E.fragments a b w) (I.inside a b); tails = map ((a , b) ∷_) (E.cuts w)
  theorem (later (a , b) {w} q) = I.prune-append f heads tails ∙ cong₂ _++_ (vanish-head a b w (once q)) (vanish-tail (a , b) (E.cuts w) (theorem q))
    where heads = map (E.fragments a b w) (I.inside a b); tails = map ((a , b) ∷_) (E.cuts w)

  zero : (probe : P.Four) {w : E.Word} → Twice w → P.parity (P.Pullback.apply p probe) (E.cuts w) ≡ false
  zero probe {w} h = P.parity-cong (P.Pullback.computes p probe) (E.cuts w)
    ∙ P.parity-prune (P.read probe) f (E.cuts w) ∙ cong (P.parity (P.read probe)) (theorem h)
