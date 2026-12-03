{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableMilnorBarCupEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
open import Cubical.Data.Bool using (Bool; _and_)
import Cubical.Data.List as L
import Cubical.Data.Vec as V
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.CommRing
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import HopfInvariantOne.Algebra.MilnorWordTestSubstitution as Maps
import HopfInvariantOne.Algebra.MilnorWordVariableNaturality as Natural
import HopfInvariantOne.Algebra.MilnorConcatenation as Cat
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.MilnorNormalizedMultiplication as Mul
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.WordVariableBlockSeparation as Sep
import HopfInvariantOne.Algebra.ProjectiveMilnorWordVariables as Vars
import HopfInvariantOne.Geometry.StableMilnorCobarWordFaces as Face

private
  join : {T : Type₀} (k l : ℕ) → (F.Fin k → T) → (F.Fin l → T) → F.Fin (k +ℕ l) → T
  join zero l a b j = b j
  join (suc k) l a b F.zero = a F.zero
  join (suc k) l a b (F.suc j) = join k l (λ i → a (F.suc i)) b j
  first : {T : Type₀} (k l : ℕ) (a : F.Fin k → T) (b : F.Fin l → T) (j : F.Fin k) → join k l a b (Cat.left k l j) ≡ a j
  first (suc k) l a b F.zero = refl
  first (suc k) l a b (F.suc j) = first k l (λ i → a (F.suc i)) b j
  second : {T : Type₀} (k l : ℕ) (a : F.Fin k → T) (b : F.Fin l → T) (j : F.Fin l) → join k l a b (Cat.right k l j) ≡ b j
  second zero l a b j = refl
  second (suc k) l a b j = second k l (λ i → a (F.suc i)) b j

module At (p q : ℕ) where
  module S = Sep.At p q
  module P = Face.At p
  module Q = Face.At q
  module T = Face.At (p +ℕ q)
  module Left = Natural.At S.left S.Left.hom S.Left.monomial
  module Right = Natural.At S.right S.Right.hom S.Right.monomial
  module Product (k l : ℕ) (a : P.Blocks k) (b : Q.Blocks l) where
    private
      A : T.Blocks k
      A = λ i → L.map S.left (a i)
      B : T.Blocks l
      B = λ i → L.map S.right (b i)
    blocks : T.Blocks (k +ℕ l)
    blocks = join k l A B
    private
      module Combined = T.Product k l blocks
      left : ∀ x → T.Test.hom Combined.left .fst x ≡ S.Left.hom .fst (P.Test.hom a .fst x)
      left = Maps.Agreement.agrees (T.Test.hom Combined.left) (S.Left.hom ∘cr P.Test.hom a)
        (λ c → cong (λ v → DS.base v c) (sym (S.zeros p q)))
        (λ { (i , h) → cong (λ w → T.W.wordValue w (suc h)) (first k l A B i) ∙ sym (Left.word (a i) (suc h)) })
      right : ∀ x → T.Test.hom Combined.right .fst x ≡ S.Right.hom .fst (Q.Test.hom b .fst x)
      right = Maps.Agreement.agrees (T.Test.hom Combined.right) (S.Right.hom ∘cr Q.Test.hom b)
        (λ c → cong (λ v → DS.base v c) (sym (S.zeros p q)))
        (λ { (i , h) → cong (λ w → T.W.wordValue w (suc h)) (second k l A B i) ∙ sym (Right.word (b i) (suc h)) })
    full : (v : Vars.Grade p) (u : Vars.Grade q) (x : Full.C k .fst) (y : Full.C l .fst) →
      T.Read.reader (v V.++ u) blocks .fst (Cat.concatenate k l x y)
      ≡ P.Read.reader v a .fst x and Q.Read.reader u b .fst y
    full v u x y = cong (Vars.At.coeff (p +ℕ q) (v V.++ u) .fst) (Combined.full x y ∙ cong₂ T.A._·_ (left x) (right y))
      ∙ S.pairing v u (P.Test.hom a .fst x) (Q.Test.hom b .fst y)
    normalized : (v : Vars.Grade p) (u : Vars.Grade q) (x : MN.N k .fst) (y : MN.N l .fst) →
      T.Read.reader (v V.++ u) blocks .fst (Mul.product k l x y .fst) ≡ P.Read.reader v a .fst (x .fst) and Q.Read.reader u b .fst (y .fst)
    normalized v u x y = full v u (x .fst) (y .fst)
