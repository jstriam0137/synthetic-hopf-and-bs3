{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TernaryComparison where

-- A common nonzero value detects equality of two homomorphisms
-- from a cyclic group, provided both images have exponent three.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
import TodaTorsion

module At {A B : Group₀} (x : fst A)
  (gen : (v : fst A) → Σ[ n ∈ ℕ ] pos n ℤ[ A ]· x ≡ v)
  (f g : GroupHom A B)
  (p : pos 3 ℤ[ B ]· fst f x ≡ GroupStr.1g (snd B))
  (q : pos 3 ℤ[ B ]· fst g x ≡ GroupStr.1g (snd B)) where
  private
    module F = TodaTorsion.CyclicImage f x gen 1 p
    module G = TodaTorsion.CyclicImage g x gen 1 q
    module M = GroupStr (snd B)
    open IsGroupHom
    index : fst A → Fin 3
    index v = pos (fst (gen v)) ℤ[ ℤGroup/ 3 ]· (1 , tt)

    abstract
      recover : (i : Fin 3) → F.map i ≡ G.map i → ¬ (G.map i ≡ M.1g) → fst f x ≡ fst g x
      recover (0 , _) _ nz = Empty.rec (nz (pres1 (snd G.hom)))
      recover (1 , _) e _ = sym (M.·IdR _) ∙ e ∙ M.·IdR _
      recover (2 , _) e _ = sym (M.·IdR _) ∙ pres· (snd F.hom) (2 , tt) (2 , tt)
        ∙ cong₂ M._·_ e e ∙ sym (pres· (snd G.hom) (2 , tt) (2 , tt)) ∙ M.·IdR _

  abstract
    compare : (r : fst A) → fst f r ≡ fst g r → ¬ (fst g r ≡ M.1g) → (v : fst A) → fst f v ≡ fst g v
    compare r agree nz v = cong (fst f) (sym (snd (gen v))) ∙ homPresℤ· f x (pos n)
      ∙ cong (pos n ℤ[ B ]·_) same ∙ sym (homPresℤ· g x (pos n)) ∙ cong (fst g) (snd (gen v))
      where
      n k : ℕ
      n = fst (gen v)
      k = fst (gen r)
      a : F.map (index r) ≡ fst f r
      a = homPresℤ· F.hom (1 , tt) (pos k) ∙ cong (pos k ℤ[ B ]·_) (M.·IdR _)
        ∙ sym (homPresℤ· f x (pos k)) ∙ cong (fst f) (snd (gen r))
      b : G.map (index r) ≡ fst g r
      b = homPresℤ· G.hom (1 , tt) (pos k) ∙ cong (pos k ℤ[ B ]·_) (M.·IdR _)
        ∙ sym (homPresℤ· g x (pos k)) ∙ cong (fst g) (snd (gen r))
      same : fst f x ≡ fst g x
      same = recover (index r) (a ∙ agree ∙ sym b) (λ z → nz (sym b ∙ z))
