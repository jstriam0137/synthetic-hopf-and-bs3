{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module SyntheticGeometry.BS3.Octahedral.TriangleRewriting where

-- The original binary (2,3,4) triangle rewriting proof, translated into
-- ordinary cubical paths. All 66 equations and 96 adjacent-generator
-- cases are proofs in an arbitrary group; finite evaluation is used only
-- for the independent, explicit 48-element positive-word readback.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sigma
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck using (fzero; fsuc)
import SyntheticGeometry.BS3.Octahedral.BinaryOctahedral as B

data Letter : Type₀ where
  turn back cycle uncycle central : Letter

spelling : B.Form → List Letter
spelling (fzero , fzero , fzero) = []
spelling (fzero , fzero , (fsuc fzero)) = (turn ∷ [])
spelling (fzero , fzero , (fsuc (fsuc fzero))) = (turn ∷ turn ∷ [])
spelling (fzero , fzero , (fsuc (fsuc (fsuc fzero)))) = (back ∷ central ∷ [])
spelling (fzero , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) = (central ∷ [])
spelling (fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = (turn ∷ central ∷ [])
spelling (fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = (back ∷ back ∷ [])
spelling (fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = (back ∷ [])
spelling (fzero , (fsuc fzero) , fzero) = (back ∷ back ∷ uncycle ∷ turn ∷ uncycle ∷ [])
spelling (fzero , (fsuc fzero) , (fsuc fzero)) = (back ∷ uncycle ∷ turn ∷ uncycle ∷ [])
spelling (fzero , (fsuc fzero) , (fsuc (fsuc fzero))) = (uncycle ∷ turn ∷ uncycle ∷ [])
spelling (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) = (uncycle ∷ back ∷ back ∷ cycle ∷ [])
spelling (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) = (back ∷ back ∷ cycle ∷ back ∷ cycle ∷ [])
spelling (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = (back ∷ cycle ∷ back ∷ cycle ∷ [])
spelling (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = (cycle ∷ back ∷ cycle ∷ [])
spelling (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = (uncycle ∷ turn ∷ turn ∷ cycle ∷ [])
spelling ((fsuc fzero) , fzero , fzero) = (cycle ∷ [])
spelling ((fsuc fzero) , fzero , (fsuc fzero)) = (turn ∷ cycle ∷ [])
spelling ((fsuc fzero) , fzero , (fsuc (fsuc fzero))) = (turn ∷ turn ∷ cycle ∷ [])
spelling ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc fzero)))) = (back ∷ cycle ∷ central ∷ [])
spelling ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) = (cycle ∷ central ∷ [])
spelling ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = (uncycle ∷ back ∷ [])
spelling ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = (back ∷ back ∷ cycle ∷ [])
spelling ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = (back ∷ cycle ∷ [])
spelling ((fsuc fzero) , (fsuc fzero) , fzero) = (back ∷ back ∷ uncycle ∷ turn ∷ [])
spelling ((fsuc fzero) , (fsuc fzero) , (fsuc fzero)) = (back ∷ uncycle ∷ turn ∷ [])
spelling ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc fzero))) = (uncycle ∷ turn ∷ [])
spelling ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) = (turn ∷ uncycle ∷ turn ∷ [])
spelling ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) = (back ∷ cycle ∷ turn ∷ turn ∷ [])
spelling ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = (cycle ∷ turn ∷ turn ∷ [])
spelling ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = (uncycle ∷ turn ∷ central ∷ [])
spelling ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = (uncycle ∷ back ∷ cycle ∷ turn ∷ [])
spelling ((fsuc (fsuc fzero)) , fzero , fzero) = (uncycle ∷ [])
spelling ((fsuc (fsuc fzero)) , fzero , (fsuc fzero)) = (turn ∷ uncycle ∷ [])
spelling ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc fzero))) = (back ∷ cycle ∷ turn ∷ [])
spelling ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc fzero)))) = (cycle ∷ turn ∷ [])
spelling ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) = (uncycle ∷ central ∷ [])
spelling ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = (uncycle ∷ back ∷ cycle ∷ [])
spelling ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = (back ∷ back ∷ uncycle ∷ [])
spelling ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = (back ∷ uncycle ∷ [])
spelling ((fsuc (fsuc fzero)) , (fsuc fzero) , fzero) = (turn ∷ uncycle ∷ turn ∷ turn ∷ [])
spelling ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc fzero)) = (back ∷ uncycle ∷ turn ∷ cycle ∷ [])
spelling ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc fzero))) = (uncycle ∷ turn ∷ cycle ∷ [])
spelling ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) = (uncycle ∷ back ∷ back ∷ [])
spelling ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) = (back ∷ back ∷ cycle ∷ back ∷ [])
spelling ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = (back ∷ cycle ∷ back ∷ [])
spelling ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = (cycle ∷ back ∷ [])
spelling ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = (uncycle ∷ turn ∷ turn ∷ [])

positive-spelling : B.Form → List Bool
positive-spelling (fzero , fzero , fzero) = []
positive-spelling (fzero , fzero , (fsuc fzero)) = (true ∷ [])
positive-spelling (fzero , fzero , (fsuc (fsuc fzero))) = (true ∷ true ∷ [])
positive-spelling (fzero , fzero , (fsuc (fsuc (fsuc fzero)))) = (true ∷ true ∷ true ∷ [])
positive-spelling (fzero , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) = (true ∷ true ∷ true ∷ true ∷ [])
positive-spelling (fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = (true ∷ true ∷ true ∷ true ∷ true ∷ [])
positive-spelling (fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = (true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ [])
positive-spelling (fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = (true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ [])
positive-spelling (fzero , (fsuc fzero) , fzero) = (true ∷ false ∷ false ∷ true ∷ true ∷ false ∷ [])
positive-spelling (fzero , (fsuc fzero) , (fsuc fzero)) = (false ∷ true ∷ true ∷ true ∷ false ∷ true ∷ [])
positive-spelling (fzero , (fsuc fzero) , (fsuc (fsuc fzero))) = (false ∷ true ∷ true ∷ true ∷ false ∷ [])
positive-spelling (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) = (true ∷ false ∷ true ∷ true ∷ true ∷ false ∷ [])
positive-spelling (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) = (false ∷ true ∷ true ∷ false ∷ false ∷ true ∷ [])
positive-spelling (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = (false ∷ true ∷ true ∷ false ∷ false ∷ [])
positive-spelling (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = (true ∷ false ∷ true ∷ true ∷ false ∷ false ∷ [])
positive-spelling (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = (false ∷ false ∷ true ∷ true ∷ false ∷ [])
positive-spelling ((fsuc fzero) , fzero , fzero) = (false ∷ [])
positive-spelling ((fsuc fzero) , fzero , (fsuc fzero)) = (true ∷ false ∷ [])
positive-spelling ((fsuc fzero) , fzero , (fsuc (fsuc fzero))) = (true ∷ true ∷ false ∷ [])
positive-spelling ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc fzero)))) = (true ∷ true ∷ true ∷ false ∷ [])
positive-spelling ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) = (true ∷ true ∷ true ∷ true ∷ false ∷ [])
positive-spelling ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = (true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ [])
positive-spelling ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = (true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ [])
positive-spelling ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = (false ∷ true ∷ true ∷ false ∷ true ∷ [])
positive-spelling ((fsuc fzero) , (fsuc fzero) , fzero) = (true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ [])
positive-spelling ((fsuc fzero) , (fsuc fzero) , (fsuc fzero)) = (true ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ [])
positive-spelling ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc fzero))) = (false ∷ false ∷ true ∷ [])
positive-spelling ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) = (true ∷ false ∷ false ∷ true ∷ [])
positive-spelling ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) = (true ∷ true ∷ false ∷ false ∷ true ∷ [])
positive-spelling ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = (false ∷ true ∷ true ∷ [])
positive-spelling ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = (true ∷ false ∷ true ∷ true ∷ [])
positive-spelling ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = (true ∷ true ∷ false ∷ true ∷ true ∷ [])
positive-spelling ((fsuc (fsuc fzero)) , fzero , fzero) = (false ∷ false ∷ [])
positive-spelling ((fsuc (fsuc fzero)) , fzero , (fsuc fzero)) = (true ∷ false ∷ false ∷ [])
positive-spelling ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc fzero))) = (true ∷ true ∷ false ∷ false ∷ [])
positive-spelling ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc fzero)))) = (false ∷ true ∷ [])
positive-spelling ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) = (true ∷ false ∷ true ∷ [])
positive-spelling ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = (true ∷ true ∷ false ∷ true ∷ [])
positive-spelling ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = (true ∷ true ∷ true ∷ false ∷ true ∷ [])
positive-spelling ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = (true ∷ true ∷ true ∷ true ∷ false ∷ true ∷ [])
positive-spelling ((fsuc (fsuc fzero)) , (fsuc fzero) , fzero) = (true ∷ false ∷ false ∷ true ∷ true ∷ [])
positive-spelling ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc fzero)) = (true ∷ true ∷ false ∷ false ∷ true ∷ true ∷ [])
positive-spelling ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc fzero))) = (false ∷ true ∷ true ∷ true ∷ [])
positive-spelling ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) = (true ∷ false ∷ true ∷ true ∷ true ∷ [])
positive-spelling ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) = (true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ [])
positive-spelling ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = (false ∷ true ∷ true ∷ false ∷ [])
positive-spelling ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = (true ∷ false ∷ true ∷ true ∷ false ∷ [])
positive-spelling ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = (false ∷ false ∷ true ∷ true ∷ [])

generator : Bool → B.Form
generator true = B.a
generator false = B.c

walk : B.Form → List Bool → B.Form
walk b [] = b
walk b (s ∷ rest) = walk (B.multiply b (generator s)) rest

represents : (b : B.Form) → walk B.identity (positive-spelling b) ≡ b
represents (fzero , fzero , fzero) = refl
represents (fzero , fzero , (fsuc fzero)) = refl
represents (fzero , fzero , (fsuc (fsuc fzero))) = refl
represents (fzero , fzero , (fsuc (fsuc (fsuc fzero)))) = refl
represents (fzero , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
represents (fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
represents (fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
represents (fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
represents (fzero , (fsuc fzero) , fzero) = refl
represents (fzero , (fsuc fzero) , (fsuc fzero)) = refl
represents (fzero , (fsuc fzero) , (fsuc (fsuc fzero))) = refl
represents (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) = refl
represents (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
represents (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
represents (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
represents (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
represents ((fsuc fzero) , fzero , fzero) = refl
represents ((fsuc fzero) , fzero , (fsuc fzero)) = refl
represents ((fsuc fzero) , fzero , (fsuc (fsuc fzero))) = refl
represents ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc fzero)))) = refl
represents ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
represents ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
represents ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
represents ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
represents ((fsuc fzero) , (fsuc fzero) , fzero) = refl
represents ((fsuc fzero) , (fsuc fzero) , (fsuc fzero)) = refl
represents ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc fzero))) = refl
represents ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) = refl
represents ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
represents ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
represents ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
represents ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
represents ((fsuc (fsuc fzero)) , fzero , fzero) = refl
represents ((fsuc (fsuc fzero)) , fzero , (fsuc fzero)) = refl
represents ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc fzero))) = refl
represents ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc fzero)))) = refl
represents ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
represents ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
represents ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
represents ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
represents ((fsuc (fsuc fzero)) , (fsuc fzero) , fzero) = refl
represents ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc fzero)) = refl
represents ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc fzero))) = refl
represents ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) = refl
represents ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
represents ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
represents ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
represents ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl

module Words {ℓ : Level} {G : Group ℓ} (a c z : G .fst) where
  private
    module K = GroupStr (G .snd)
    infixl 7 _*_
    _*_ = K._·_
    inv = K.inv
    unit = K.1g

  letter : Letter → G .fst
  letter turn = a
  letter back = inv a
  letter cycle = c
  letter uncycle = inv c
  letter central = z

  run : List Letter → G .fst → G .fst
  run [] t = t
  run (s ∷ rest) t = letter s * run rest t

  value : List Letter → G .fst
  value w = run w unit

  run-product : (w : List Letter) (t : G .fst) → run w t ≡ value w * t
  run-product [] t = sym (K.·IdL t)
  run-product (s ∷ w) t = cong (letter s *_) (run-product w t)
    ∙ K.·Assoc (letter s) (value w) t

  from-value : (w v : List Letter) → value w ≡ value v
    → (t : G .fst) → run w t ≡ run v t
  from-value w v e t = run-product w t ∙ cong (_* t) e ∙ sym (run-product v t)

  module Relations (a4 : (a * a) * (a * a) ≡ z) (c3 : (c * c) * c ≡ unit)
    (ac2 : (a * c) * (a * c) ≡ z) (zz : z * z ≡ unit)
    (za : z * a ≡ a * z) (zc : z * c ≡ c * z) where

    rule0 : (t : G .fst) → run (turn ∷ turn ∷ turn ∷ turn ∷ []) t ≡ run (central ∷ []) t
    rule0 = from-value _ _
      (cong (λ x → a * (a * (a * x))) (K.·IdR a)
        ∙ K.·Assoc a a (a * a) ∙ a4 ∙ sym (K.·IdR z))

    rule1 : (t : G .fst) → run (cycle ∷ cycle ∷ cycle ∷ []) t ≡ run [] t
    rule1 = from-value _ _
      (cong (λ x → c * (c * x)) (K.·IdR c) ∙ K.·Assoc c c c ∙ c3)

    rule2 : (t : G .fst) → run (turn ∷ cycle ∷ turn ∷ cycle ∷ []) t ≡ run (central ∷ []) t
    rule2 = from-value _ _
      (cong (λ x → a * (c * (a * x))) (K.·IdR c)
        ∙ K.·Assoc a c (a * c) ∙ ac2 ∙ sym (K.·IdR z))

    rule3 : (t : G .fst) → run (central ∷ central ∷ []) t ≡ run [] t
    rule3 = from-value _ _ (cong (z *_) (K.·IdR z) ∙ zz)

    rule4 : (t : G .fst) → run (central ∷ turn ∷ []) t ≡ run (turn ∷ central ∷ []) t
    rule4 = from-value _ _ (cong (z *_) (K.·IdR a) ∙ za ∙ sym (cong (a *_) (K.·IdR z)))

    rule5 : (t : G .fst) → run (central ∷ cycle ∷ []) t ≡ run (cycle ∷ central ∷ []) t
    rule5 = from-value _ _ (cong (z *_) (K.·IdR c) ∙ zc ∙ sym (cong (c *_) (K.·IdR z)))

    rule6 : (t : G .fst) → run (turn ∷ back ∷ []) t ≡ run [] t
    rule6 = from-value _ _ (cong (a *_) (K.·IdR (inv a)) ∙ K.·InvR a)

    rule7 : (t : G .fst) → run (back ∷ turn ∷ []) t ≡ run [] t
    rule7 = from-value _ _ (cong (inv a *_) (K.·IdR a) ∙ K.·InvL a)

    rule8 : (t : G .fst) → run (cycle ∷ uncycle ∷ []) t ≡ run [] t
    rule8 = from-value _ _ (cong (c *_) (K.·IdR (inv c)) ∙ K.·InvR c)

    rule9 : (t : G .fst) → run (uncycle ∷ cycle ∷ []) t ≡ run [] t
    rule9 = from-value _ _ (cong (inv c *_) (K.·IdR c) ∙ K.·InvL c)

    rule10 : (t : G .fst) → run (cycle ∷ turn ∷ cycle ∷ central ∷ []) t ≡ run (turn ∷ turn ∷ turn ∷ central ∷ []) t
    rule10 t = ((sym ((rule0 (run (cycle ∷ turn ∷ cycle ∷ []) t)) ∙ ((rule5 (run (turn ∷ cycle ∷ []) t)) ∙ ((cong (run (cycle ∷ [])) (rule4 (run (cycle ∷ []) t))) ∙ (cong (run (cycle ∷ turn ∷ [])) (rule5 t)))))) ∙ (cong (run (turn ∷ turn ∷ turn ∷ [])) (rule2 t)))

    rule11 : (t : G .fst) → run (cycle ∷ cycle ∷ central ∷ []) t ≡ run (turn ∷ cycle ∷ turn ∷ []) t
    rule11 t = ((sym ((rule2 (run (cycle ∷ cycle ∷ []) t)) ∙ ((rule5 (run (cycle ∷ []) t)) ∙ (cong (run (cycle ∷ [])) (rule5 t))))) ∙ (cong (run (turn ∷ cycle ∷ turn ∷ [])) (rule1 t)))

    rule12 : (t : G .fst) → run (turn ∷ turn ∷ turn ∷ []) t ≡ run (central ∷ back ∷ []) t
    rule12 t = ((sym (cong (run (turn ∷ turn ∷ turn ∷ [])) (rule6 t))) ∙ (rule0 (run (back ∷ []) t)))

    rule13 : (t : G .fst) → run (turn ∷ central ∷ back ∷ []) t ≡ run (central ∷ []) t
    rule13 t = ((sym (rule4 (run (back ∷ []) t))) ∙ (cong (run (central ∷ [])) (rule6 t)))

    rule14 : (t : G .fst) → run (central ∷ back ∷ []) t ≡ run (back ∷ central ∷ []) t
    rule14 t = ((sym ((rule7 (run (turn ∷ turn ∷ turn ∷ []) t)) ∙ (rule12 t))) ∙ (cong (run (back ∷ [])) (rule0 t)))

    rule15 : (t : G .fst) → run (cycle ∷ turn ∷ cycle ∷ []) t ≡ run (back ∷ central ∷ []) t
    rule15 t = ((sym (rule7 (run (cycle ∷ turn ∷ cycle ∷ []) t))) ∙ (cong (run (back ∷ [])) (rule2 t)))

    rule16 : (t : G .fst) → run (cycle ∷ cycle ∷ []) t ≡ run (uncycle ∷ []) t
    rule16 t = ((sym (cong (run (cycle ∷ cycle ∷ [])) (rule8 t))) ∙ (rule1 (run (uncycle ∷ []) t)))

    rule17 : (t : G .fst) → run (turn ∷ cycle ∷ turn ∷ []) t ≡ run (central ∷ uncycle ∷ []) t
    rule17 t = ((sym (cong (run (turn ∷ cycle ∷ turn ∷ [])) (rule8 t))) ∙ (rule2 (run (uncycle ∷ []) t)))

    rule18 : (t : G .fst) → run (cycle ∷ central ∷ uncycle ∷ []) t ≡ run (central ∷ []) t
    rule18 t = ((sym (rule5 (run (uncycle ∷ []) t))) ∙ (cong (run (central ∷ [])) (rule8 t)))

    rule19 : (t : G .fst) → run (cycle ∷ turn ∷ central ∷ uncycle ∷ []) t ≡ run (back ∷ cycle ∷ []) t
    rule19 t = ((sym ((cong (run (cycle ∷ turn ∷ cycle ∷ [])) (rule5 t)) ∙ ((cong (run (cycle ∷ turn ∷ [])) (rule11 t)) ∙ (cong (run (cycle ∷ turn ∷ [])) (rule17 t))))) ∙ ((rule10 (run (cycle ∷ []) t)) ∙ ((cong (run (turn ∷ turn ∷ turn ∷ [])) (rule5 t)) ∙ ((rule12 (run (cycle ∷ central ∷ []) t)) ∙ ((rule14 (run (cycle ∷ central ∷ []) t)) ∙ ((cong (run (back ∷ [])) (rule5 (run (central ∷ []) t))) ∙ (cong (run (back ∷ cycle ∷ [])) (rule3 t))))))))

    rule20 : (t : G .fst) → run (turn ∷ cycle ∷ central ∷ []) t ≡ run (uncycle ∷ back ∷ []) t
    rule20 t = ((sym (rule9 (run (turn ∷ cycle ∷ central ∷ []) t))) ∙ ((cong (run (uncycle ∷ [])) (rule10 t)) ∙ ((cong (run (uncycle ∷ [])) (rule12 (run (central ∷ []) t))) ∙ ((cong (run (uncycle ∷ [])) (rule14 (run (central ∷ []) t))) ∙ (cong (run (uncycle ∷ back ∷ [])) (rule3 t))))))

    rule21 : (t : G .fst) → run (central ∷ uncycle ∷ central ∷ uncycle ∷ []) t ≡ run (cycle ∷ []) t
    rule21 t = ((sym ((cong (run (turn ∷ cycle ∷ turn ∷ [])) (rule11 t)) ∙ ((rule17 (run (turn ∷ cycle ∷ turn ∷ []) t)) ∙ (cong (run (central ∷ uncycle ∷ [])) (rule17 t))))) ∙ ((rule2 (run (cycle ∷ central ∷ []) t)) ∙ ((rule5 (run (central ∷ []) t)) ∙ (cong (run (cycle ∷ [])) (rule3 t)))))

    rule22 : (t : G .fst) → run (central ∷ uncycle ∷ central ∷ []) t ≡ run (uncycle ∷ []) t
    rule22 t = ((sym ((rule11 (run (central ∷ []) t)) ∙ (rule17 (run (central ∷ []) t)))) ∙ ((cong (run (cycle ∷ cycle ∷ [])) (rule3 t)) ∙ (rule16 t)))

    rule23 : (t : G .fst) → run (central ∷ uncycle ∷ turn ∷ []) t ≡ run (uncycle ∷ turn ∷ central ∷ []) t
    rule23 t = ((sym ((rule11 (run (turn ∷ []) t)) ∙ (rule17 (run (turn ∷ []) t)))) ∙ ((cong (run (cycle ∷ cycle ∷ [])) (rule4 t)) ∙ (rule16 (run (turn ∷ central ∷ []) t))))

    rule24 : (t : G .fst) → run (uncycle ∷ central ∷ uncycle ∷ []) t ≡ run (cycle ∷ central ∷ []) t
    rule24 t = ((sym ((cong (run (uncycle ∷ [])) (rule11 t)) ∙ (cong (run (uncycle ∷ [])) (rule17 t)))) ∙ (rule9 (run (cycle ∷ central ∷ []) t)))

    rule25 : (t : G .fst) → run (turn ∷ turn ∷ central ∷ []) t ≡ run (back ∷ back ∷ []) t
    rule25 t = ((sym ((rule0 (run (turn ∷ turn ∷ []) t)) ∙ ((rule4 (run (turn ∷ []) t)) ∙ (cong (run (turn ∷ [])) (rule4 t))))) ∙ ((cong (run (turn ∷ turn ∷ turn ∷ [])) (rule12 t)) ∙ ((rule12 (run (central ∷ back ∷ []) t)) ∙ ((rule14 (run (central ∷ back ∷ []) t)) ∙ (cong (run (back ∷ [])) (rule3 (run (back ∷ []) t)))))))

    rule26 : (t : G .fst) → run (back ∷ back ∷ central ∷ []) t ≡ run (turn ∷ turn ∷ []) t
    rule26 t = ((sym ((rule12 (run (back ∷ []) t)) ∙ ((rule14 (run (back ∷ []) t)) ∙ (cong (run (back ∷ [])) (rule14 t))))) ∙ (cong (run (turn ∷ turn ∷ [])) (rule6 t)))

    rule27 : (t : G .fst) → run (uncycle ∷ back ∷ central ∷ []) t ≡ run (turn ∷ cycle ∷ []) t
    rule27 t = ((sym ((cong (run (cycle ∷ cycle ∷ [])) (rule14 t)) ∙ (rule16 (run (back ∷ central ∷ []) t)))) ∙ ((rule11 (run (back ∷ []) t)) ∙ (cong (run (turn ∷ cycle ∷ [])) (rule6 t))))

    rule28 : (t : G .fst) → run (back ∷ central ∷ uncycle ∷ []) t ≡ run (cycle ∷ turn ∷ []) t
    rule28 t = ((sym (rule15 (run (uncycle ∷ []) t))) ∙ (cong (run (cycle ∷ turn ∷ [])) (rule8 t)))

    rule29 : (t : G .fst) → run (central ∷ uncycle ∷ uncycle ∷ []) t ≡ run (cycle ∷ central ∷ []) t
    rule29 t = ((sym ((cong (run (turn ∷ cycle ∷ turn ∷ [])) (rule16 t)) ∙ (rule17 (run (uncycle ∷ []) t)))) ∙ ((rule2 (run (cycle ∷ []) t)) ∙ (rule5 t)))

    rule30 : (t : G .fst) → run (uncycle ∷ uncycle ∷ []) t ≡ run (cycle ∷ []) t
    rule30 t = ((sym (rule16 (run (uncycle ∷ []) t))) ∙ (cong (run (cycle ∷ [])) (rule8 t)))

    rule31 : (t : G .fst) → run (central ∷ uncycle ∷ []) t ≡ run (uncycle ∷ central ∷ []) t
    rule31 t = ((sym ((rule11 t) ∙ (rule17 t))) ∙ (rule16 (run (central ∷ []) t)))

    rule32 : (t : G .fst) → run (cycle ∷ back ∷ central ∷ []) t ≡ run (uncycle ∷ turn ∷ cycle ∷ []) t
    rule32 t = ((sym (cong (run (cycle ∷ [])) (rule15 t))) ∙ (rule16 (run (turn ∷ cycle ∷ []) t)))

    rule33 : (t : G .fst) → run (cycle ∷ turn ∷ uncycle ∷ []) t ≡ run (back ∷ cycle ∷ central ∷ []) t
    rule33 t = ((sym (cong (run (cycle ∷ turn ∷ [])) (rule16 t))) ∙ ((rule15 (run (cycle ∷ []) t)) ∙ (cong (run (back ∷ [])) (rule5 t))))

    rule34 : (t : G .fst) → run (cycle ∷ turn ∷ central ∷ []) t ≡ run (back ∷ uncycle ∷ []) t
    rule34 t = ((sym ((rule0 (run (cycle ∷ turn ∷ []) t)) ∙ ((rule5 (run (turn ∷ []) t)) ∙ (cong (run (cycle ∷ [])) (rule4 t))))) ∙ ((cong (run (turn ∷ turn ∷ turn ∷ [])) (rule17 t)) ∙ ((rule12 (run (central ∷ uncycle ∷ []) t)) ∙ ((rule14 (run (central ∷ uncycle ∷ []) t)) ∙ (cong (run (back ∷ [])) (rule3 (run (uncycle ∷ []) t)))))))

    rule35 : (t : G .fst) → run (turn ∷ uncycle ∷ turn ∷ cycle ∷ []) t ≡ run (uncycle ∷ back ∷ back ∷ []) t
    rule35 t = ((sym ((cong (run (turn ∷ cycle ∷ [])) (rule12 t)) ∙ ((cong (run (turn ∷ cycle ∷ [])) (rule14 t)) ∙ (cong (run (turn ∷ [])) (rule32 t))))) ∙ ((rule17 (run (turn ∷ turn ∷ []) t)) ∙ ((rule23 (run (turn ∷ []) t)) ∙ ((cong (run (uncycle ∷ turn ∷ [])) (rule4 t)) ∙ (cong (run (uncycle ∷ [])) (rule25 t))))))

    rule36 : (t : G .fst) → run (turn ∷ uncycle ∷ central ∷ []) t ≡ run (uncycle ∷ back ∷ cycle ∷ []) t
    rule36 t = ((sym ((rule1 (run (turn ∷ central ∷ uncycle ∷ []) t)) ∙ (cong (run (turn ∷ [])) (rule31 t)))) ∙ ((cong (run (cycle ∷ cycle ∷ [])) (rule19 t)) ∙ (rule16 (run (back ∷ cycle ∷ []) t))))

    rule37 : (t : G .fst) → run (back ∷ uncycle ∷ back ∷ []) t ≡ run (cycle ∷ central ∷ []) t
    rule37 t = ((sym (cong (run (back ∷ [])) (rule20 t))) ∙ (rule7 (run (cycle ∷ central ∷ []) t)))

    rule38 : (t : G .fst) → run (turn ∷ turn ∷ uncycle ∷ back ∷ []) t ≡ run (back ∷ cycle ∷ []) t
    rule38 t = ((sym (cong (run (turn ∷ turn ∷ [])) (rule20 t))) ∙ ((rule12 (run (cycle ∷ central ∷ []) t)) ∙ ((rule14 (run (cycle ∷ central ∷ []) t)) ∙ ((cong (run (back ∷ [])) (rule5 (run (central ∷ []) t))) ∙ (cong (run (back ∷ cycle ∷ [])) (rule3 t))))))

    rule39 : (t : G .fst) → run (uncycle ∷ back ∷ uncycle ∷ []) t ≡ run (turn ∷ central ∷ []) t
    rule39 t = ((sym (rule20 (run (uncycle ∷ []) t))) ∙ (cong (run (turn ∷ [])) (rule18 t)))

    rule40 : (t : G .fst) → run (uncycle ∷ back ∷ cycle ∷ central ∷ []) t ≡ run (turn ∷ uncycle ∷ []) t
    rule40 t = ((sym ((rule20 (run (uncycle ∷ central ∷ uncycle ∷ []) t)) ∙ (cong (run (uncycle ∷ back ∷ [])) (rule24 t)))) ∙ ((cong (run (turn ∷ cycle ∷ [])) (rule21 t)) ∙ (cong (run (turn ∷ [])) (rule16 t))))

    rule41 : (t : G .fst) → run (back ∷ uncycle ∷ central ∷ []) t ≡ run (cycle ∷ turn ∷ []) t
    rule41 t = ((sym ((rule10 (run (uncycle ∷ central ∷ []) t)) ∙ ((rule12 (run (central ∷ uncycle ∷ central ∷ []) t)) ∙ ((rule14 (run (central ∷ uncycle ∷ central ∷ []) t)) ∙ (cong (run (back ∷ [])) (rule3 (run (uncycle ∷ central ∷ []) t))))))) ∙ ((cong (run (cycle ∷ turn ∷ cycle ∷ [])) (rule22 t)) ∙ (cong (run (cycle ∷ turn ∷ [])) (rule8 t))))

    rule42 : (t : G .fst) → run (cycle ∷ back ∷ back ∷ []) t ≡ run (back ∷ uncycle ∷ turn ∷ []) t
    rule42 t = ((sym ((cong (run (cycle ∷ turn ∷ cycle ∷ [])) (rule23 t)) ∙ ((cong (run (cycle ∷ turn ∷ [])) (rule8 (run (turn ∷ central ∷ []) t))) ∙ (cong (run (cycle ∷ [])) (rule25 t))))) ∙ ((rule10 (run (uncycle ∷ turn ∷ []) t)) ∙ ((rule12 (run (central ∷ uncycle ∷ turn ∷ []) t)) ∙ ((rule14 (run (central ∷ uncycle ∷ turn ∷ []) t)) ∙ (cong (run (back ∷ [])) (rule3 (run (uncycle ∷ turn ∷ []) t)))))))

    rule43 : (t : G .fst) → run (turn ∷ uncycle ∷ back ∷ []) t ≡ run (back ∷ back ∷ cycle ∷ []) t
    rule43 t = ((sym ((cong (run (turn ∷ turn ∷ [])) (rule5 t)) ∙ (cong (run (turn ∷ [])) (rule20 t)))) ∙ (rule25 (run (cycle ∷ []) t)))

    rule44 : (t : G .fst) → run (back ∷ back ∷ back ∷ []) t ≡ run (turn ∷ central ∷ []) t
    rule44 t = ((sym (cong (run (back ∷ [])) (rule25 t))) ∙ (rule7 (run (turn ∷ central ∷ []) t)))

    rule45 : (t : G .fst) → run (back ∷ back ∷ cycle ∷ central ∷ []) t ≡ run (turn ∷ turn ∷ cycle ∷ []) t
    rule45 t = ((sym ((rule25 (run (uncycle ∷ central ∷ uncycle ∷ []) t)) ∙ (cong (run (back ∷ back ∷ [])) (rule24 t)))) ∙ (cong (run (turn ∷ turn ∷ [])) (rule21 t)))

    rule46 : (t : G .fst) → run (turn ∷ turn ∷ uncycle ∷ []) t ≡ run (back ∷ cycle ∷ turn ∷ []) t
    rule46 t = ((sym (cong (run (turn ∷ turn ∷ [])) (rule22 t))) ∙ ((rule25 (run (uncycle ∷ central ∷ []) t)) ∙ (cong (run (back ∷ [])) (rule41 t))))

    rule47 : (t : G .fst) → run (back ∷ back ∷ uncycle ∷ turn ∷ central ∷ []) t ≡ run (back ∷ cycle ∷ turn ∷ turn ∷ []) t
    rule47 t = ((sym (cong (run (back ∷ back ∷ [])) (rule23 t))) ∙ ((rule26 (run (uncycle ∷ turn ∷ []) t)) ∙ (rule46 (run (turn ∷ []) t))))

    rule48 : (t : G .fst) → run (turn ∷ cycle ∷ back ∷ []) t ≡ run (uncycle ∷ turn ∷ turn ∷ []) t
    rule48 t = ((sym (rule27 (run (back ∷ []) t))) ∙ ((cong (run (uncycle ∷ back ∷ [])) (rule14 t)) ∙ (cong (run (uncycle ∷ [])) (rule26 t))))

    rule49 : (t : G .fst) → run (back ∷ uncycle ∷ turn ∷ central ∷ []) t ≡ run (cycle ∷ turn ∷ turn ∷ []) t
    rule49 t = ((sym (cong (run (back ∷ [])) (rule23 t))) ∙ (rule28 (run (turn ∷ []) t)))

    rule50 : (t : G .fst) → run (cycle ∷ back ∷ cycle ∷ central ∷ []) t ≡ run (uncycle ∷ turn ∷ uncycle ∷ []) t
    rule50 t = ((sym (cong (run (cycle ∷ back ∷ [])) (rule5 t))) ∙ ((rule32 (run (cycle ∷ []) t)) ∙ (cong (run (uncycle ∷ turn ∷ [])) (rule16 t))))

    rule51 : (t : G .fst) → run (cycle ∷ back ∷ uncycle ∷ []) t ≡ run (uncycle ∷ turn ∷ central ∷ []) t
    rule51 t = ((sym (cong (run (cycle ∷ back ∷ [])) (rule22 t))) ∙ ((rule32 (run (uncycle ∷ central ∷ []) t)) ∙ (cong (run (uncycle ∷ turn ∷ [])) (rule8 (run (central ∷ []) t)))))

    rule52 : (t : G .fst) → run (cycle ∷ turn ∷ turn ∷ cycle ∷ []) t ≡ run (back ∷ cycle ∷ back ∷ []) t
    rule52 t = ((sym (cong (run (cycle ∷ turn ∷ [])) (rule27 t))) ∙ ((rule33 (run (back ∷ central ∷ []) t)) ∙ ((cong (run (back ∷ cycle ∷ [])) (rule14 (run (central ∷ []) t))) ∙ (cong (run (back ∷ cycle ∷ back ∷ [])) (rule3 t)))))

    rule53 : (t : G .fst) → run (uncycle ∷ back ∷ back ∷ uncycle ∷ []) t ≡ run (turn ∷ uncycle ∷ turn ∷ []) t
    rule53 t = ((sym ((rule35 (run (cycle ∷ cycle ∷ []) t)) ∙ (cong (run (uncycle ∷ back ∷ back ∷ [])) (rule16 t)))) ∙ (cong (run (turn ∷ uncycle ∷ turn ∷ [])) (rule1 t)))

    rule54 : (t : G .fst) → run (turn ∷ uncycle ∷ turn ∷ uncycle ∷ []) t ≡ run (uncycle ∷ back ∷ back ∷ cycle ∷ []) t
    rule54 t = ((sym (cong (run (turn ∷ uncycle ∷ turn ∷ [])) (rule16 t))) ∙ (rule35 (run (cycle ∷ []) t)))

    rule55 : (t : G .fst) → run (turn ∷ uncycle ∷ turn ∷ central ∷ []) t ≡ run (uncycle ∷ back ∷ cycle ∷ turn ∷ []) t
    rule55 t = ((sym (cong (run (turn ∷ uncycle ∷ turn ∷ [])) (rule18 t))) ∙ ((rule35 (run (central ∷ uncycle ∷ []) t)) ∙ ((cong (run (uncycle ∷ [])) (rule26 (run (uncycle ∷ []) t))) ∙ (cong (run (uncycle ∷ [])) (rule46 t)))))

    rule56 : (t : G .fst) → run (uncycle ∷ back ∷ cycle ∷ back ∷ []) t ≡ run (turn ∷ turn ∷ cycle ∷ []) t
    rule56 t = ((sym (rule36 (run (back ∷ []) t))) ∙ ((cong (run (turn ∷ uncycle ∷ [])) (rule14 t)) ∙ (cong (run (turn ∷ [])) (rule27 t))))

    rule57 : (t : G .fst) → run (back ∷ uncycle ∷ turn ∷ turn ∷ []) t ≡ run (cycle ∷ back ∷ []) t
    rule57 t = ((sym (cong (run (back ∷ uncycle ∷ [])) (rule26 t))) ∙ ((rule37 (run (back ∷ central ∷ []) t)) ∙ ((cong (run (cycle ∷ [])) (rule14 (run (central ∷ []) t))) ∙ (cong (run (cycle ∷ back ∷ [])) (rule3 t)))))

    rule58 : (t : G .fst) → run (cycle ∷ back ∷ cycle ∷ turn ∷ []) t ≡ run (back ∷ cycle ∷ back ∷ cycle ∷ []) t
    rule58 t = ((sym ((cong (run (cycle ∷ turn ∷ [])) (rule40 t)) ∙ (cong (run (cycle ∷ [])) (rule46 t)))) ∙ ((rule33 (run (back ∷ cycle ∷ central ∷ []) t)) ∙ ((cong (run (back ∷ cycle ∷ [])) (rule14 (run (cycle ∷ central ∷ []) t))) ∙ ((cong (run (back ∷ cycle ∷ back ∷ [])) (rule5 (run (central ∷ []) t))) ∙ (cong (run (back ∷ cycle ∷ back ∷ cycle ∷ [])) (rule3 t))))))

    rule59 : (t : G .fst) → run (back ∷ back ∷ cycle ∷ turn ∷ []) t ≡ run (turn ∷ uncycle ∷ []) t
    rule59 t = ((sym (rule43 (run (turn ∷ []) t))) ∙ (cong (run (turn ∷ uncycle ∷ [])) (rule7 t)))

    rule60 : (t : G .fst) → run (back ∷ back ∷ uncycle ∷ turn ∷ cycle ∷ []) t ≡ run (turn ∷ uncycle ∷ turn ∷ turn ∷ []) t
    rule60 t = ((sym ((rule43 (run (back ∷ central ∷ []) t)) ∙ (cong (run (back ∷ back ∷ [])) (rule32 t)))) ∙ (cong (run (turn ∷ uncycle ∷ [])) (rule26 t)))

    rule61 : (t : G .fst) → run (turn ∷ uncycle ∷ turn ∷ turn ∷ cycle ∷ []) t ≡ run (back ∷ back ∷ uncycle ∷ turn ∷ uncycle ∷ []) t
    rule61 t = ((sym (cong (run (turn ∷ uncycle ∷ [])) (rule45 t))) ∙ ((rule43 (run (back ∷ cycle ∷ central ∷ []) t)) ∙ (cong (run (back ∷ back ∷ [])) (rule50 t))))

    rule62 : (t : G .fst) → run (uncycle ∷ turn ∷ uncycle ∷ turn ∷ []) t ≡ run (back ∷ uncycle ∷ turn ∷ uncycle ∷ []) t
    rule62 t = ((sym (rule50 (run (turn ∷ []) t))) ∙ ((cong (run (cycle ∷ back ∷ cycle ∷ [])) (rule4 t)) ∙ ((cong (run (cycle ∷ back ∷ [])) (rule34 t)) ∙ (rule42 (run (uncycle ∷ []) t)))))

    rule63 : (t : G .fst) → run (cycle ∷ back ∷ cycle ∷ back ∷ []) t ≡ run (uncycle ∷ turn ∷ turn ∷ cycle ∷ []) t
    rule63 t = ((sym (cong (run (cycle ∷ [])) (rule52 t))) ∙ (rule16 (run (turn ∷ turn ∷ cycle ∷ []) t)))

    rule64 : (t : G .fst) → run (uncycle ∷ back ∷ cycle ∷ turn ∷ turn ∷ []) t ≡ run (back ∷ back ∷ cycle ∷ back ∷ []) t
    rule64 t = ((sym (cong (run (uncycle ∷ [])) (rule47 t))) ∙ ((rule53 (run (turn ∷ central ∷ []) t)) ∙ ((cong (run (turn ∷ uncycle ∷ [])) (rule25 t)) ∙ (rule43 (run (back ∷ []) t)))))

    rule65 : (t : G .fst) → run (uncycle ∷ back ∷ back ∷ cycle ∷ back ∷ []) t ≡ run (back ∷ back ∷ cycle ∷ back ∷ cycle ∷ []) t
    rule65 t = ((sym (rule54 (run (back ∷ []) t))) ∙ ((cong (run (turn ∷ uncycle ∷ [])) (rule43 t)) ∙ (rule43 (run (back ∷ cycle ∷ []) t))))

    append-turn : (b : B.Form) (t : G .fst) → run (spelling b) (a * t) ≡ run (spelling (B.multiply b B.a)) t
    append-turn (fzero , fzero , fzero) t = refl
    append-turn (fzero , fzero , (fsuc fzero)) t = refl
    append-turn (fzero , fzero , (fsuc (fsuc fzero))) t = ((rule12 t) ∙ (rule14 t))
    append-turn (fzero , fzero , (fsuc (fsuc (fsuc fzero)))) t = ((cong (run (back ∷ [])) (rule4 t)) ∙ (rule7 (run (central ∷ []) t)))
    append-turn (fzero , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) t = (rule4 t)
    append-turn (fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) t = ((cong (run (turn ∷ [])) (rule4 t)) ∙ (rule25 t))
    append-turn (fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) t = (cong (run (back ∷ [])) (rule7 t))
    append-turn (fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) t = (rule7 t)
    append-turn (fzero , (fsuc fzero) , fzero) t = ((cong (run (back ∷ back ∷ [])) (rule62 t)) ∙ ((rule44 (run (uncycle ∷ turn ∷ uncycle ∷ []) t)) ∙ ((cong (run (turn ∷ [])) (rule23 (run (uncycle ∷ []) t))) ∙ ((cong (run (turn ∷ uncycle ∷ turn ∷ [])) (rule31 t)) ∙ ((cong (run (turn ∷ uncycle ∷ [])) (rule36 t)) ∙ ((cong (run (turn ∷ [])) (rule30 (run (back ∷ cycle ∷ []) t))) ∙ (rule48 (run (cycle ∷ []) t))))))))
    append-turn (fzero , (fsuc fzero) , (fsuc fzero)) t = (cong (run (back ∷ [])) (rule62 t))
    append-turn (fzero , (fsuc fzero) , (fsuc (fsuc fzero))) t = (rule62 t)
    append-turn (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) t = (cong (run (uncycle ∷ [])) (rule59 t))
    append-turn (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) t = ((cong (run (back ∷ back ∷ [])) (rule58 t)) ∙ ((rule44 (run (cycle ∷ back ∷ cycle ∷ []) t)) ∙ ((cong (run (turn ∷ [])) (rule5 (run (back ∷ cycle ∷ []) t))) ∙ ((cong (run (turn ∷ cycle ∷ [])) (rule14 (run (cycle ∷ []) t))) ∙ ((cong (run (turn ∷ cycle ∷ back ∷ [])) (rule5 t)) ∙ ((rule48 (run (cycle ∷ central ∷ []) t)) ∙ ((cong (run (uncycle ∷ turn ∷ [])) (rule20 t)) ∙ (cong (run (uncycle ∷ [])) (rule43 t)))))))))
    append-turn (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) t = (cong (run (back ∷ [])) (rule58 t))
    append-turn (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) t = (rule58 t)
    append-turn (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) t = ((cong (run (uncycle ∷ turn ∷ [])) (rule17 t)) ∙ ((cong (run (uncycle ∷ turn ∷ [])) (rule31 t)) ∙ ((cong (run (uncycle ∷ [])) (rule36 t)) ∙ (rule30 (run (back ∷ cycle ∷ []) t)))))
    append-turn ((fsuc fzero) , fzero , fzero) t = refl
    append-turn ((fsuc fzero) , fzero , (fsuc fzero)) t = ((rule17 t) ∙ (rule31 t))
    append-turn ((fsuc fzero) , fzero , (fsuc (fsuc fzero))) t = ((cong (run (turn ∷ [])) (rule17 t)) ∙ ((cong (run (turn ∷ [])) (rule31 t)) ∙ (rule36 t)))
    append-turn ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc fzero)))) t = ((cong (run (back ∷ cycle ∷ [])) (rule4 t)) ∙ (cong (run (back ∷ [])) (rule34 t)))
    append-turn ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) t = ((cong (run (cycle ∷ [])) (rule4 t)) ∙ (rule34 t))
    append-turn ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) t = (cong (run (uncycle ∷ [])) (rule7 t))
    append-turn ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) t = (rule59 t)
    append-turn ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) t = refl
    append-turn ((fsuc fzero) , (fsuc fzero) , fzero) t = (cong (run (back ∷ [])) (rule57 t))
    append-turn ((fsuc fzero) , (fsuc fzero) , (fsuc fzero)) t = (rule57 t)
    append-turn ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc fzero))) t = refl
    append-turn ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) t = refl
    append-turn ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) t = ((cong (run (back ∷ cycle ∷ [])) (rule12 t)) ∙ ((cong (run (back ∷ cycle ∷ [])) (rule14 t)) ∙ (cong (run (back ∷ [])) (rule32 t))))
    append-turn ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) t = ((cong (run (cycle ∷ [])) (rule12 t)) ∙ ((cong (run (cycle ∷ [])) (rule14 t)) ∙ (rule32 t)))
    append-turn ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) t = ((cong (run (uncycle ∷ turn ∷ [])) (rule4 t)) ∙ (cong (run (uncycle ∷ [])) (rule25 t)))
    append-turn ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) t = (rule64 t)
    append-turn ((fsuc (fsuc fzero)) , fzero , fzero) t = refl
    append-turn ((fsuc (fsuc fzero)) , fzero , (fsuc fzero)) t = refl
    append-turn ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc fzero))) t = refl
    append-turn ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc fzero)))) t = refl
    append-turn ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) t = (cong (run (uncycle ∷ [])) (rule4 t))
    append-turn ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) t = refl
    append-turn ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) t = refl
    append-turn ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) t = refl
    append-turn ((fsuc (fsuc fzero)) , (fsuc fzero) , fzero) t = ((cong (run (turn ∷ uncycle ∷ [])) (rule12 t)) ∙ ((cong (run (turn ∷ uncycle ∷ [])) (rule14 t)) ∙ (cong (run (turn ∷ [])) (rule27 t))))
    append-turn ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc fzero)) t = ((cong (run (back ∷ uncycle ∷ [])) (rule17 t)) ∙ (cong (run (back ∷ [])) (rule24 t)))
    append-turn ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc fzero))) t = ((cong (run (uncycle ∷ [])) (rule17 t)) ∙ (rule24 t))
    append-turn ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) t = (cong (run (uncycle ∷ back ∷ [])) (rule7 t))
    append-turn ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) t = (cong (run (back ∷ back ∷ cycle ∷ [])) (rule7 t))
    append-turn ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) t = (cong (run (back ∷ cycle ∷ [])) (rule7 t))
    append-turn ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) t = (cong (run (cycle ∷ [])) (rule7 t))
    append-turn ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) t = ((cong (run (uncycle ∷ [])) (rule12 t)) ∙ ((cong (run (uncycle ∷ [])) (rule14 t)) ∙ (rule27 t)))

    append-cycle : (b : B.Form) (t : G .fst) → run (spelling b) (c * t) ≡ run (spelling (B.multiply b B.c)) t
    append-cycle (fzero , fzero , fzero) t = refl
    append-cycle (fzero , fzero , (fsuc fzero)) t = refl
    append-cycle (fzero , fzero , (fsuc (fsuc fzero))) t = refl
    append-cycle (fzero , fzero , (fsuc (fsuc (fsuc fzero)))) t = (cong (run (back ∷ [])) (rule5 t))
    append-cycle (fzero , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) t = (rule5 t)
    append-cycle (fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) t = ((cong (run (turn ∷ [])) (rule5 t)) ∙ (rule20 t))
    append-cycle (fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) t = refl
    append-cycle (fzero , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) t = refl
    append-cycle (fzero , (fsuc fzero) , fzero) t = (cong (run (back ∷ back ∷ uncycle ∷ turn ∷ [])) (rule9 t))
    append-cycle (fzero , (fsuc fzero) , (fsuc fzero)) t = (cong (run (back ∷ uncycle ∷ turn ∷ [])) (rule9 t))
    append-cycle (fzero , (fsuc fzero) , (fsuc (fsuc fzero))) t = (cong (run (uncycle ∷ turn ∷ [])) (rule9 t))
    append-cycle (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) t = ((cong (run (uncycle ∷ back ∷ back ∷ [])) (rule16 t)) ∙ (rule53 t))
    append-cycle (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) t = ((cong (run (back ∷ back ∷ cycle ∷ back ∷ [])) (rule16 t)) ∙ ((cong (run (back ∷ back ∷ [])) (rule51 t)) ∙ (rule47 t)))
    append-cycle (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) t = ((cong (run (back ∷ cycle ∷ back ∷ [])) (rule16 t)) ∙ ((cong (run (back ∷ [])) (rule51 t)) ∙ (rule49 t)))
    append-cycle (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) t = ((cong (run (cycle ∷ back ∷ [])) (rule16 t)) ∙ (rule51 t))
    append-cycle (fzero , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) t = ((cong (run (uncycle ∷ turn ∷ turn ∷ [])) (rule16 t)) ∙ (cong (run (uncycle ∷ [])) (rule46 t)))
    append-cycle ((fsuc fzero) , fzero , fzero) t = (rule16 t)
    append-cycle ((fsuc fzero) , fzero , (fsuc fzero)) t = (cong (run (turn ∷ [])) (rule16 t))
    append-cycle ((fsuc fzero) , fzero , (fsuc (fsuc fzero))) t = ((cong (run (turn ∷ turn ∷ [])) (rule16 t)) ∙ (rule46 t))
    append-cycle ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc fzero)))) t = ((cong (run (back ∷ cycle ∷ [])) (rule5 t)) ∙ ((cong (run (back ∷ [])) (rule11 t)) ∙ (rule7 (run (cycle ∷ turn ∷ []) t))))
    append-cycle ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) t = ((cong (run (cycle ∷ [])) (rule5 t)) ∙ ((rule11 t) ∙ ((rule17 t) ∙ (rule31 t))))
    append-cycle ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) t = refl
    append-cycle ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) t = (cong (run (back ∷ back ∷ [])) (rule16 t))
    append-cycle ((fsuc fzero) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) t = (cong (run (back ∷ [])) (rule16 t))
    append-cycle ((fsuc fzero) , (fsuc fzero) , fzero) t = (rule60 t)
    append-cycle ((fsuc fzero) , (fsuc fzero) , (fsuc fzero)) t = refl
    append-cycle ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc fzero))) t = refl
    append-cycle ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) t = (rule35 t)
    append-cycle ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) t = (cong (run (back ∷ [])) (rule52 t))
    append-cycle ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) t = (rule52 t)
    append-cycle ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) t = ((cong (run (uncycle ∷ turn ∷ [])) (rule5 t)) ∙ ((cong (run (uncycle ∷ [])) (rule20 t)) ∙ (rule30 (run (back ∷ []) t))))
    append-cycle ((fsuc fzero) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) t = ((cong (run (uncycle ∷ back ∷ [])) (rule15 t)) ∙ (cong (run (uncycle ∷ [])) (rule26 t)))
    append-cycle ((fsuc (fsuc fzero)) , fzero , fzero) t = (rule9 t)
    append-cycle ((fsuc (fsuc fzero)) , fzero , (fsuc fzero)) t = (cong (run (turn ∷ [])) (rule9 t))
    append-cycle ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc fzero))) t = ((cong (run (back ∷ [])) (rule15 t)) ∙ (rule26 t))
    append-cycle ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc fzero)))) t = (rule15 t)
    append-cycle ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc fzero))))) t = ((cong (run (uncycle ∷ [])) (rule5 t)) ∙ (rule9 (run (central ∷ []) t)))
    append-cycle ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) t = ((cong (run (uncycle ∷ back ∷ [])) (rule16 t)) ∙ (rule39 t))
    append-cycle ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) t = (cong (run (back ∷ back ∷ [])) (rule9 t))
    append-cycle ((fsuc (fsuc fzero)) , fzero , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) t = (cong (run (back ∷ [])) (rule9 t))
    append-cycle ((fsuc (fsuc fzero)) , (fsuc fzero) , fzero) t = (rule61 t)
    append-cycle ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc fzero)) t = (cong (run (back ∷ uncycle ∷ turn ∷ [])) (rule16 t))
    append-cycle ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc fzero))) t = (cong (run (uncycle ∷ turn ∷ [])) (rule16 t))
    append-cycle ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc fzero)))) t = refl
    append-cycle ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc fzero))))) t = refl
    append-cycle ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) t = refl
    append-cycle ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) t = refl
    append-cycle ((fsuc (fsuc fzero)) , (fsuc fzero) , (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) t = refl

    lifted : Bool → G .fst
    lifted true = a
    lifted false = c

    triangle-lift : B.Form → G .fst
    triangle-lift b = value (spelling b)

    step-image : (b : B.Form) (s : Bool)
      → triangle-lift (B.multiply b (generator s)) ≡ triangle-lift b * lifted s
    step-image b true = sym (append-turn b unit)
      ∙ cong (run (spelling b)) (K.·IdR a) ∙ run-product (spelling b) a
    step-image b false = sym (append-cycle b unit)
      ∙ cong (run (spelling b)) (K.·IdR c) ∙ run-product (spelling b) c

    multiply-word : (x : B.Form) (w : List Bool) (y : B.Form)
      → triangle-lift (B.multiply x y) ≡ triangle-lift x * triangle-lift y
      → triangle-lift (B.multiply x (walk y w)) ≡ triangle-lift x * triangle-lift (walk y w)
    multiply-word x [] y h = h
    multiply-word x (s ∷ w) y h = multiply-word x w (B.multiply y (generator s))
      (cong triangle-lift (B.associative x y (generator s))
        ∙ step-image (B.multiply x y) s
        ∙ cong (_* lifted s) h
        ∙ sym (K.·Assoc (triangle-lift x) (triangle-lift y) (lifted s))
        ∙ cong (triangle-lift x *_) (sym (step-image y s)))

    preserves-multiply : (x y : B.Form)
      → triangle-lift (B.multiply x y) ≡ triangle-lift x * triangle-lift y
    preserves-multiply x y = subst
      (λ y → triangle-lift (B.multiply x y) ≡ triangle-lift x * triangle-lift y)
      (represents y)
      (multiply-word x (positive-spelling y) B.identity
        (cong triangle-lift (B.right-identity x) ∙ sym (K.·IdR (triangle-lift x))))

    binary-triangle-hom : GroupHom B.binary-octahedral-group G
    binary-triangle-hom = triangle-lift , makeIsGroupHom preserves-multiply

    binary-triangle-turn : binary-triangle-hom .fst B.a ≡ a
    binary-triangle-turn = K.·IdR a

    binary-triangle-cycle : binary-triangle-hom .fst B.c ≡ c
    binary-triangle-cycle = K.·IdR c

    binary-triangle-central : binary-triangle-hom .fst B.minus-one ≡ z
    binary-triangle-central = K.·IdR z
