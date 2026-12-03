{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.WangFourCycles where

-- Four distinct boundaries exhaust a cycle group once its elements
-- inject into two Boolean coordinates. The image preimage is returned
-- explicitly, by the finite pigeonhole theorem on five indices.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.FinData.Base as D
import Cubical.Data.Fin.Base as Bound
import Cubical.Data.Fin.Properties as F

Pair = Bool × Bool
private
  out : Pair → D.Fin 4
  out (false , false) = D.zero
  out (false , true) = D.suc D.zero
  out (true , false) = D.suc (D.suc D.zero)
  out (true , true) = D.suc (D.suc (D.suc D.zero))
  back : D.Fin 4 → Pair
  back D.zero = false , false
  back (D.suc D.zero) = false , true
  back (D.suc (D.suc D.zero)) = true , false
  back (D.suc (D.suc (D.suc D.zero))) = true , true
  ret : (i : Pair) → back (out i) ≡ i
  ret (false , false) = refl
  ret (false , true) = refl
  ret (true , false) = refl
  ret (true , true) = refl
  sec : (i : D.Fin 4) → out (back i) ≡ i
  sec D.zero = refl
  sec (D.suc D.zero) = refl
  sec (D.suc (D.suc D.zero)) = refl
  sec (D.suc (D.suc (D.suc D.zero))) = refl

module At (X : Type₀) (put : Pair → X)
  (separate : (a b : Pair) → put a ≡ put b → a ≡ b)
  (coordinates : X → Pair) (injective : (x y : X) → coordinates x ≡ coordinates y → x ≡ y) where
  covers : (x : X) → Σ[ i ∈ Pair ] put i ≡ x
  covers x = finish (F.Fin→FinData 5 i) (F.Fin→FinData 5 j) diff equal
    where
    entry : D.Fin 5 → X
    entry D.zero = x
    entry (D.suc t) = put (back t)
    read : Bound.Fin 5 → D.Fin 4
    read = λ t → out (coordinates (entry (F.Fin→FinData 5 t)))
    collision = F.pigeonhole-special {n = 4} (λ t → F.FinData→Fin 4 (read t))
    i = collision .fst
    j = collision .snd .fst
    diff : ¬ (F.Fin→FinData 5 i ≡ F.Fin→FinData 5 j)
    diff h = collision .snd .snd .fst (sym (F.secFin 5 i) ∙ cong (F.FinData→Fin 5) h ∙ F.secFin 5 j)
    same : read i ≡ read j
    same = sym (F.retFin 4 (read i)) ∙ cong (F.Fin→FinData 4) (collision .snd .snd .snd) ∙ F.retFin 4 (read j)
    equal : entry (F.Fin→FinData 5 i) ≡ entry (F.Fin→FinData 5 j)
    equal = injective a b (sym (ret (coordinates a)) ∙ cong back same ∙ ret (coordinates b))
      where
      a = entry (F.Fin→FinData 5 i)
      b = entry (F.Fin→FinData 5 j)
    finish : (a b : D.Fin 5) → ¬ (a ≡ b) → entry a ≡ entry b → Σ[ t ∈ Pair ] put t ≡ x
    finish D.zero D.zero h e = Empty.rec (h refl)
    finish D.zero (D.suc b) h e = back b , sym e
    finish (D.suc a) D.zero h e = back a , e
    finish (D.suc a) (D.suc b) h e = Empty.rec (h (cong D.suc (sym (sec a) ∙ cong out (separate (back a) (back b) e) ∙ sec b)))
