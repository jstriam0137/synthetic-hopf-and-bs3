{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.ChronologicalBlockExchange where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.Vec as V
import Cubical.Data.Vec.OperationsNat as Vec
import HopfInvariantOne.Algebra.ProjectiveMilnorWordVariables as Vars
import HopfInvariantOne.Algebra.WordVariableBlockSeparation as S
import HopfInvariantOne.Algebra.ProjectiveCoefficientReindexing as Rename

split : ∀ p q → Vars.Grade (p + q) → Vars.Grade p × Vars.Grade q
split zero q v = V.[] , v
split (suc p) q (a V.∷ v) = (a V.∷ split p q v .fst) , split p q v .snd
restore : ∀ p q v → split p q v .fst V.++ split p q v .snd ≡ v
restore zero q v = refl
restore (suc p) q (a V.∷ v) = cong (a V.∷_) (restore p q v)
on-join : ∀ {p q} (u : Vars.Grade p) (v : Vars.Grade q) → split p q (u V.++ v) ≡ (u , v)
on-join V.[] v = refl
on-join (a V.∷ u) v = cong (λ uv → (a V.∷ uv .fst) , uv .snd) (on-join u v)
swap : ∀ p q → Vars.Grade (p + q) → Vars.Grade (q + p)
swap p q v = split p q v .snd V.++ split p q v .fst
swap-join : ∀ {p q} (u : Vars.Grade p) (v : Vars.Grade q) → swap p q (u V.++ v) ≡ v V.++ u
swap-join u v = cong (λ uv → uv .snd V.++ uv .fst) (on-join u v)
inverse : ∀ p q v → swap q p (swap p q v) ≡ v
inverse p q v = swap-join (split p q v .snd) (split p q v .fst) ∙ restore p q v

module At (p q : ℕ) where
  forward = swap p q
  module S₁ = S.At p q
  module S₂ = S.At q p
  unit : forward (V.replicate 0) ≡ V.replicate 0
  unit = cong forward (sym (S₁.zeros p q)) ∙ swap-join (V.replicate {n = p} 0) (V.replicate {n = q} 0) ∙ S₂.zeros q p
  plus : ∀ x y → forward (x Vec.+n-vec y) ≡ forward x Vec.+n-vec forward y
  plus x y = cong forward (cong₂ Vec._+n-vec_ (sym (restore p q x)) (sym (restore p q y)) ∙ S₁.append-plus a c b d)
    ∙ swap-join (a Vec.+n-vec c) (b Vec.+n-vec d) ∙ sym (S₂.append-plus b d a c)
    where
    a = split p q x .fst
    b = split p q x .snd
    c = split p q y .fst
    d = split p q y .snd
  injective : ∀ x y → forward x ≡ forward y → x ≡ y
  injective x y e = sym (inverse p q x) ∙ cong (swap q p) e ∙ inverse p q y
  module Action = Rename.At forward unit plus injective
