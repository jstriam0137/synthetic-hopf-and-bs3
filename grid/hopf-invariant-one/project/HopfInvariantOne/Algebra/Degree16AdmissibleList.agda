{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.Degree16AdmissibleList where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.List.Base using ([]; _∷_)
import Cubical.Data.SumFin.Base as F
import HopfInvariantOne.Algebra.AdmissibleWords as W
import HopfInvariantOne.Algebra.BoundedAdmissibleCandidates as C
open import HopfInvariantOne.Geometry.Degree16TwelveWordRead using (Index)
open Index

literal : Index → W.Word
literal w9-4-2-1 = 9 ∷ 4 ∷ 2 ∷ 1 ∷ []
literal w10-4-2 = 10 ∷ 4 ∷ 2 ∷ []
literal w10-5-1 = 10 ∷ 5 ∷ 1 ∷ []
literal w11-4-1 = 11 ∷ 4 ∷ 1 ∷ []
literal w11-5 = 11 ∷ 5 ∷ []
literal w12-3-1 = 12 ∷ 3 ∷ 1 ∷ []
literal w12-4 = 12 ∷ 4 ∷ []
literal w13-2-1 = 13 ∷ 2 ∷ 1 ∷ []
literal w13-3 = 13 ∷ 3 ∷ []
literal w14-2 = 14 ∷ 2 ∷ []
literal w15-1 = 15 ∷ 1 ∷ []
literal w16 = 16 ∷ []

private
  listed : ∀ w → C.Member w (C.candidates 16 16 32) → Σ[ i ∈ Index ] literal i ≡ w
  listed _ C.here = w9-4-2-1 , refl
  listed _ (C.next C.here) = w10-4-2 , refl
  listed _ (C.next (C.next C.here)) = w10-5-1 , refl
  listed _ (C.next (C.next (C.next C.here))) = w11-4-1 , refl
  listed _ (C.next (C.next (C.next (C.next C.here)))) = w11-5 , refl
  listed _ (C.next (C.next (C.next (C.next (C.next C.here))))) = w12-3-1 , refl
  listed _ (C.next (C.next (C.next (C.next (C.next (C.next C.here)))))) = w12-4 , refl
  listed _ (C.next (C.next (C.next (C.next (C.next (C.next (C.next C.here))))))) = w13-2-1 , refl
  listed _ (C.next (C.next (C.next (C.next (C.next (C.next (C.next (C.next C.here)))))))) = w13-3 , refl
  listed _ (C.next (C.next (C.next (C.next (C.next (C.next (C.next (C.next (C.next C.here))))))))) = w14-2 , refl
  listed _ (C.next (C.next (C.next (C.next (C.next (C.next (C.next (C.next (C.next (C.next C.here)))))))))) = w15-1 , refl
  listed _ (C.next (C.next (C.next (C.next (C.next (C.next (C.next (C.next (C.next (C.next (C.next C.here))))))))))) = w16 , refl
  listed _ (C.next (C.next (C.next (C.next (C.next (C.next (C.next (C.next (C.next (C.next (C.next (C.next ()))))))))))))

classify : ∀ w → W.Admissible w → W.degree w ≡ 16 → Σ[ i ∈ Index ] literal i ≡ w
classify w adm p = listed w (C.enumerates 16 w adm p)

-- The last label represents the square of the empty-word class.  The
-- other eleven labels represent the strict individual generators.
variable-at : Index → W.Strict 16
variable-at w9-4-2-1 = (9 ∷ 4 ∷ 2 ∷ 1 ∷ []) , ((8 , refl) , (1 , refl) , ((3 , refl) , (0 , refl) , ((1 , refl) , (0 , refl) , ((0 , refl) , tt , (tt))))) , (13 , refl)
variable-at w10-4-2 = (10 ∷ 4 ∷ 2 ∷ []) , ((9 , refl) , (2 , refl) , ((3 , refl) , (0 , refl) , ((1 , refl) , tt , (tt)))) , (11 , refl)
variable-at w10-5-1 = (10 ∷ 5 ∷ 1 ∷ []) , ((9 , refl) , (0 , refl) , ((4 , refl) , (3 , refl) , ((0 , refl) , tt , (tt)))) , (11 , refl)
variable-at w11-4-1 = (11 ∷ 4 ∷ 1 ∷ []) , ((10 , refl) , (3 , refl) , ((3 , refl) , (2 , refl) , ((0 , refl) , tt , (tt)))) , (9 , refl)
variable-at w11-5 = (11 ∷ 5 ∷ []) , ((10 , refl) , (1 , refl) , ((4 , refl) , tt , (tt))) , (9 , refl)
variable-at w12-3-1 = (12 ∷ 3 ∷ 1 ∷ []) , ((11 , refl) , (6 , refl) , ((2 , refl) , (1 , refl) , ((0 , refl) , tt , (tt)))) , (7 , refl)
variable-at w12-4 = (12 ∷ 4 ∷ []) , ((11 , refl) , (4 , refl) , ((3 , refl) , tt , (tt))) , (7 , refl)
variable-at w13-2-1 = (13 ∷ 2 ∷ 1 ∷ []) , ((12 , refl) , (9 , refl) , ((1 , refl) , (0 , refl) , ((0 , refl) , tt , (tt)))) , (5 , refl)
variable-at w13-3 = (13 ∷ 3 ∷ []) , ((12 , refl) , (7 , refl) , ((2 , refl) , tt , (tt))) , (5 , refl)
variable-at w14-2 = (14 ∷ 2 ∷ []) , ((13 , refl) , (10 , refl) , ((1 , refl) , tt , (tt))) , (3 , refl)
variable-at w15-1 = (15 ∷ 1 ∷ []) , ((14 , refl) , (13 , refl) , ((0 , refl) , tt , (tt))) , (1 , refl)
variable-at w16 = ([]) , (tt) , (15 , refl)

code : W.Word → ℕ
code (9 ∷ 4 ∷ 2 ∷ 1 ∷ []) = 1
code (10 ∷ 4 ∷ 2 ∷ []) = 2
code (10 ∷ 5 ∷ 1 ∷ []) = 3
code (11 ∷ 4 ∷ 1 ∷ []) = 4
code (11 ∷ 5 ∷ []) = 5
code (12 ∷ 3 ∷ 1 ∷ []) = 6
code (12 ∷ 4 ∷ []) = 7
code (13 ∷ 2 ∷ 1 ∷ []) = 8
code (13 ∷ 3 ∷ []) = 9
code (14 ∷ 2 ∷ []) = 10
code (15 ∷ 1 ∷ []) = 11
code _ = 0

position : Index → F.Fin 12
position w16 = F.fzero
position w9-4-2-1 = (F.fsuc F.fzero)
position w10-4-2 = (F.fsuc (F.fsuc F.fzero))
position w10-5-1 = (F.fsuc (F.fsuc (F.fsuc F.fzero)))
position w11-4-1 = (F.fsuc (F.fsuc (F.fsuc (F.fsuc F.fzero))))
position w11-5 = (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc F.fzero)))))
position w12-3-1 = (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc F.fzero))))))
position w12-4 = (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc F.fzero)))))))
position w13-2-1 = (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc F.fzero))))))))
position w13-3 = (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc F.fzero)))))))))
position w14-2 = (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc F.fzero))))))))))
position w15-1 = (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc F.fzero)))))))))))

decode : F.Fin 12 → Index
decode F.fzero = w16
decode (F.fsuc F.fzero) = w9-4-2-1
decode (F.fsuc (F.fsuc F.fzero)) = w10-4-2
decode (F.fsuc (F.fsuc (F.fsuc F.fzero))) = w10-5-1
decode (F.fsuc (F.fsuc (F.fsuc (F.fsuc F.fzero)))) = w11-4-1
decode (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc F.fzero))))) = w11-5
decode (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc F.fzero)))))) = w12-3-1
decode (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc F.fzero))))))) = w12-4
decode (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc F.fzero)))))))) = w13-2-1
decode (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc F.fzero))))))))) = w13-3
decode (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc F.fzero)))))))))) = w14-2
decode (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc F.fzero))))))))))) = w15-1

positions : Iso Index (F.Fin 12)
Iso.fun positions = position
Iso.inv positions = decode
Iso.sec positions F.fzero = refl
Iso.sec positions (F.fsuc F.fzero) = refl
Iso.sec positions (F.fsuc (F.fsuc F.fzero)) = refl
Iso.sec positions (F.fsuc (F.fsuc (F.fsuc F.fzero))) = refl
Iso.sec positions (F.fsuc (F.fsuc (F.fsuc (F.fsuc F.fzero)))) = refl
Iso.sec positions (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc F.fzero))))) = refl
Iso.sec positions (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc F.fzero)))))) = refl
Iso.sec positions (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc F.fzero))))))) = refl
Iso.sec positions (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc F.fzero)))))))) = refl
Iso.sec positions (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc F.fzero))))))))) = refl
Iso.sec positions (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc F.fzero)))))))))) = refl
Iso.sec positions (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc (F.fsuc F.fzero))))))))))) = refl
Iso.ret positions w16 = refl
Iso.ret positions w9-4-2-1 = refl
Iso.ret positions w10-4-2 = refl
Iso.ret positions w10-5-1 = refl
Iso.ret positions w11-4-1 = refl
Iso.ret positions w11-5 = refl
Iso.ret positions w12-3-1 = refl
Iso.ret positions w12-4 = refl
Iso.ret positions w13-2-1 = refl
Iso.ret positions w13-3 = refl
Iso.ret positions w14-2 = refl
Iso.ret positions w15-1 = refl
