{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.RectangularMilnorWords where

-- Literal nonempty squarefree bar words correspond to bounded actual
-- Milnor tensor monomials in the actual intersection of counit-deletion
-- kernels. All inverse maps and the exact May weight are retained.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isPropΠ; isProp×)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _·_)
open import Cubical.Data.Bool.Base using (false)
open import Cubical.Data.Bool.Properties using (isSetBool)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
import Cubical.Data.FinData.Base as Fin
import HopfInvariantOne.Algebra.ExteriorSquarefreeProduct as P
import HopfInvariantOne.Algebra.ExteriorNormalizedWords as Normal
import HopfInvariantOne.Algebra.SquarefreeRectangles as Flatten
import HopfInvariantOne.Algebra.MayBinaryRectangle as Rectangle
import HopfInvariantOne.Algebra.MayBinaryRectangleNormalization as RectangleNormal
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.MilnorNormalizationBasis as NormalBasis

module Construction (g b : ℕ) where
  module N = Normal.Construction (g · b)
  module F = Flatten.Rectangle g b

  toArray : (q : ℕ) → N.Word q → Fin.Fin q → P.Nonempty (g · b)
  toArray zero tt ()
  toArray (suc q) (a , w) Fin.zero = a
  toArray (suc q) (a , w) (Fin.suc i) = toArray q w i

  fromArray : (q : ℕ) → (Fin.Fin q → P.Nonempty (g · b)) → N.Word q
  fromArray zero f = tt
  fromArray (suc q) f = f Fin.zero , fromArray q (λ i → f (Fin.suc i))

  to-from : (q : ℕ) (f : Fin.Fin q → P.Nonempty (g · b)) (i : Fin.Fin q)
    → toArray q (fromArray q f) i ≡ f i
  to-from zero f ()
  to-from (suc q) f Fin.zero = refl
  to-from (suc q) f (Fin.suc i) = to-from q (λ j → f (Fin.suc j)) i

  from-to : (q : ℕ) (w : N.Word q) → fromArray q (toArray q w) ≡ w
  from-to zero tt = refl
  from-to (suc q) (a , w) = cong (a ,_) (from-to q w)

  module At (q : ℕ) where
    module R = Rectangle.Construction q g b

    RowsNormal : R.Rows → Type₀
    RowsNormal rows = (s : Fin.Fin q) → P.isEmpty (g · b) (F.pack (rows s)) ≡ false

    rowsNormal-is-prop : (rows : R.Rows) → isProp (RowsNormal rows)
    rowsNormal-is-prop rows = isPropΠ λ _ → isSetBool _ _

    NormalRows : Type₀
    NormalRows = Σ[ rows ∈ R.Rows ] RowsNormal rows

    rows : N.Word q → R.Rows
    rows w s = F.unpack (toArray q w s .fst)

    rows-normal : (w : N.Word q) → RowsNormal (rows w)
    rows-normal w s = cong (P.isEmpty (g · b)) (F.pack-unpack (toArray q w s .fst))
      ∙ toArray q w s .snd

    word : (rs : R.Rows) → RowsNormal rs → N.Word q
    word rs normal = fromArray q λ s → F.pack (rs s) , normal s

    word-rows : (w : N.Word q) → word (rows w) (rows-normal w) ≡ w
    word-rows w = cong (fromArray q) (funExt λ s →
      Σ≡Prop (λ _ → isSetBool _ _) (F.pack-unpack (toArray q w s .fst))) ∙ from-to q w

    rows-word : (rs : R.Rows) (normal : RowsNormal rs) → rows (word rs normal) ≡ rs
    rows-word rs normal = funExt λ s →
      cong F.unpack (cong fst (to-from q (λ t → F.pack (rs t) , normal t) s))
      ∙ F.unpack-pack (rs s)

    wordRowsEquivalence : N.Word q ≃ NormalRows
    wordRowsEquivalence = isoToEquiv (iso (λ w → rows w , rows-normal w)
      (λ rs → word (rs .fst) (rs .snd))
      (λ rs → Σ≡Prop rowsNormal-is-prop (rows-word (rs .fst) (rs .snd))) word-rows)

    BoundedNormal : R.W.M.Monomial → Type₀
    BoundedNormal m = R.Bounded m × MN.Normalized q (NormalBasis.At.P.monomial-value q m)

    boundedNormal-is-prop : (m : R.W.M.Monomial) → isProp (BoundedNormal m)
    boundedNormal-is-prop m = isProp× (R.bounded-is-prop m)
      (MN.Normalized.isPropNormalized q (NormalBasis.At.P.monomial-value q m))

    Encoded : Type₀
    Encoded = Σ[ m ∈ R.W.M.Monomial ] BoundedNormal m

    encodedRows : NormalRows → Encoded
    encodedRows rs = R.encode (rs .fst) , R.encode-bounded (rs .fst) ,
      RectangleNormal.Construction.packed-nonempty-to-normalized q g b (rs .fst) (rs .snd)

    decodedRows : Encoded → NormalRows
    decodedRows m = R.decode (m .fst) ,
      RectangleNormal.Construction.normalized-to-packed-nonempty q g b (R.decode (m .fst))
        (subst (λ z → MN.Normalized q (NormalBasis.At.P.monomial-value q z))
          (sym (R.encode-decode (m .fst) (m .snd .fst))) (m .snd .snd))

    rowsMonomialEquivalence : NormalRows ≃ Encoded
    rowsMonomialEquivalence = isoToEquiv (iso encodedRows decodedRows
      (λ m → Σ≡Prop boundedNormal-is-prop (R.encode-decode (m .fst) (m .snd .fst)))
      (λ rs → Σ≡Prop rowsNormal-is-prop (R.decode-encode (rs .fst))))

    equivalence : N.Word q ≃ Encoded
    equivalence = compEquiv wordRowsEquivalence rowsMonomialEquivalence

    encode : N.Word q → R.W.M.Monomial
    encode w = R.encode (rows w)

    encode-bounded : (w : N.Word q) → R.Bounded (encode w)
    encode-bounded w = R.encode-bounded (rows w)

    encode-normalized : (w : N.Word q)
      → MN.Normalized q (NormalBasis.At.P.monomial-value q (encode w))
    encode-normalized w = RectangleNormal.Construction.packed-nonempty-to-normalized q g b
      (rows w) (rows-normal w)

    encode-injective : (v w : N.Word q) → encode v ≡ encode w → v ≡ w
    encode-injective v w p = sym (retEq equivalence v)
      ∙ cong (invEq equivalence) (Σ≡Prop boundedNormal-is-prop p) ∙ retEq equivalence w

    weight-exact : (w : N.Word q) → R.W.weight (encode w) ≡ R.rowWeight (rows w)
    weight-exact w = R.weight-exact (rows w)
