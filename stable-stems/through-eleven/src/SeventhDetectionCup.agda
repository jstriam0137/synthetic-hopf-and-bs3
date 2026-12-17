{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventhDetectionCup where

open import Cubical.Foundations.Prelude

private
  module SeventhScale where
    -- Pull back a character separately along each of the seven cup
    -- factors. This avoids expanding a seventh power of a scalar.
    open import Cubical.Data.Nat using (ℕ; suc; snotz; ·-comm; module PlusBis)
    open import Cubical.Data.Nat.Mod using (_mod_)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
    import Cubical.Data.Empty as Empty
    open import Cubical.Relation.Nullary.Base using (¬_)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.GroupStructure
    open import Cubical.ZCohomology.RingStructure.RingLaws using (rightDistr-⌣)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import SeventhCup using (R; module Z; by; reveal; power)
    open import StemSeven.JamesPowers using (mul)
    open import StemSeven.Residues using (reduce)
    open PlusBis

    private
      inverse : (i : Fin 7) → (i ≡ Z.1g) ⊎ (Σ[ k ∈ ℕ ] pos k ℤ[ R ]· i ≡ (1 , tt))
      inverse (0 , _) = inl (toℕ-injective {k = 7} refl)
      inverse (1 , _) = inr (1 , toℕ-injective {k = 7} refl)
      inverse (2 , _) = inr (4 , toℕ-injective {k = 7} refl)
      inverse (3 , _) = inr (5 , toℕ-injective {k = 7} refl)
      inverse (4 , _) = inr (2 , toℕ-injective {k = 7} refl)
      inverse (5 , _) = inr (3 , toℕ-injective {k = 7} refl)
      inverse (6 , _) = inr (6 , toℕ-injective {k = 7} refl)
      inverse (suc (suc (suc (suc (suc (suc (suc _)))))) , ())

      cancel : (n : ℕ) (i : Fin 7) → ¬ n mod 7 ≡ 0 → pos n ℤ[ R ]· i ≡ Z.1g → i ≡ Z.1g
      cancel n i nz p with inverse i
      ... | inl e = e
      ... | inr (k , e) = Empty.rec (nz (cong (_mod 7) (sym (Cubical.Data.Nat.·-identityʳ n))
          ∙ sym (reduce 6 (1 , tt) n)
          ∙ cong fst (cong (pos n ℤ[ R ]·_) (sym e) ∙ sym (multiply R i n k)
            ∙ cong (λ d → pos d ℤ[ R ]· i) (·-comm n k) ∙ multiply R i k n
            ∙ cong (pos k ℤ[ R ]·_) p ∙ rUnitℤ· R (pos k))))

      module _ {X : Type₀} where
        Rel : (n : ℕ) → coHom n X → coHom n X → Type₀
        Rel n a b = (p : GroupHom (coHomGr n X) R) → isInKer p b → isInKer p a

        right : (n : ℕ) (v : coHom n X) → GroupHom (coHomGr 2 X) (coHomGr (2 +' n) X)
        fst (right n v) x = fst (by n x) v
        snd (right n v) = makeIsGroupHom λ x y → reveal n (x +ₕ y) v ∙ rightDistr-⌣ 2 n x y v
          ∙ cong₂ _+ₕ_ (sym (reveal n x v)) (sym (reveal n y v))

        abstract
          pair : (n : ℕ) (a b : coHom 2 X) (u v : coHom n X) →
            Rel 2 a b → Rel n u v → Rel (2 +' n) (fst (by n a) u) (fst (by n b) v)
          pair n a b u v rel prev p z = prev (compGroupHom (by n a) p)
            (rel (compGroupHom (right n v) p) z)

          raise : (a b : coHom 2 X) → Rel 2 a b → Rel 14 (power a) (power b)
          raise a b rel = pair 12 a b _ _ rel (pair 10 a b _ _ rel (pair 8 a b _ _ rel (pair 6 a b _ _ rel
            (pair 4 a b _ _ rel (pair 2 a b a b rel rel)))))

    abstract
      scale : {X : Type₀} (p : GroupHom (coHomGr 14 X) R) (n : ℕ) (a : coHom 2 X) →
        ¬ n mod 7 ≡ 0 → isInKer p (power (mul n a)) → isInKer p (power a)
      scale p n a nz = raise a (mul n a) (λ q e →
        cancel n (fst q a) nz (sym (homPresℤ· q a (pos n)) ∙ e)) p

      sign : {X : Type₀} (p : GroupHom (coHomGr 14 X) R) (a : coHom 2 X) →
        isInKer p (power (-ₕ a)) → isInKer p (power a)
      sign p a = raise a (-ₕ a) (λ q e → sym (GroupTheory.invInv R (fst q a))
        ∙ cong Z.inv (sym (IsGroupHom.presinv (snd q) a) ∙ e) ∙ GroupTheory.inv1g R) p

module ProjectiveDetect where
    -- The top power of the Euler class on CP⁷ is a unit modulo seven.
    -- A class coming from ΩS³ must vanish under the same measurement.
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv
    open import Cubical.Data.Nat using (ℕ; snotz; module PlusBis)
    open import Cubical.Data.Nat.Mod using (_mod_)
    open import Cubical.Data.Int using (pos)
    open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.Data.Empty using (⊥; isProp⊥)
    open import Cubical.Relation.Nullary using (¬_)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.GroupStructure
    open import Cubical.ZCohomology.RingStructure.CupProduct
    open import StemThree.CyclicCoordinateBound using (modulo)
    open import StemSeven.JamesPowers using (mul)
    open import StemSeven.FifthRead using (read; power-read)
    open import SeventhCup using (power; by; reveal; R; vanishes)
    open SeventhScale using (scale; sign)
    open import StemSeven.ProjectiveExtension using (module CP; L; basis; obs; extend'; Extension)
    open import SeventhCoordinate using (t; incl7; injective; pull14)
    import SeventhCoordinate as Coord
    import SeventhEuler as Unit
    import StemSeven.CircleFifth as Circle
    import StemSeven.ProjectiveExtension as P
    open PlusBis

    private
      module Natural {A B : Type₀} (f : A → B) where
        cup : (n : ℕ) (a : coHom 2 B) (b : coHom n B) →
          fst (by n (coHomFun 2 f a)) (coHomFun n f b) ≡ coHomFun (2 +' n) f (fst (by n a) b)
        cup n a b = reveal n _ _ ∙ actual a b ∙ cong (coHomFun _ f) (sym (reveal n a b))
          where
          actual : (x : coHom 2 B) (y : coHom n B) →
            coHomFun 2 f x ⌣ coHomFun n f y ≡ coHomFun (2 +' n) f (x ⌣ y)
          actual = ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ _ _ → refl

        abstract
          natural : (a : coHom 2 B) → power (coHomFun 2 f a) ≡ coHomFun 14 f (power a)
          natural a = cong (fst (by 12 b)) (cong (fst (by 10 b)) (cong (fst (by 8 b))
            (cong (fst (by 6 b)) (cong (fst (by 4 b)) (cup 2 a a) ∙ cup 4 a x)
              ∙ cup 6 a y) ∙ cup 8 a z) ∙ cup 10 a t₁₀) ∙ cup 12 a t₁₂
            where
            b : coHom 2 A
            b = coHomFun 2 f a
            x : coHom 4 B
            x = fst (by 2 a) a
            y : coHom 6 B
            y = fst (by 4 a) x
            z : coHom 8 B
            z = fst (by 6 a) y
            t₁₀ : coHom 10 B
            t₁₀ = fst (by 8 a) z
            t₁₂ : coHom 12 B
            t₁₂ = fst (by 10 a) t₁₀

      X = CP.HP 7
      B = CP.HP 1
      V = coHomGr 2 B
      restrict = coHomMorph 2 incl7
      ev : GroupHom (coHomGr 14 X) R
      ev = compGroupHom (GroupEquiv→GroupHom (compGroupEquiv (invGroupEquiv pull14) Unit.top)) (modulo 6)

      abstract
        survives : ¬ isInKer ev (power t)
        survives h = snotz (cong fst (sym unit ∙ h))
          where
          unit : fst ev (power t) ≡ fst (modulo 6) (pos 1)
          unit = cong (fst ev) (Natural.natural (CP.classifier 7) Circle.c)
            ∙ cong (λ v → fst (modulo 6) (fst (fst Unit.top) v))
              (retEq (fst pull14) (power Circle.c)) ∙ cong (fst (modulo 6)) Unit.top-unit

    -- A projective-line class is admissible when it extends in
    -- cohomology with a nonzero seventh power modulo seven.
    Good : (CP.HP 1 → L) → Type₀
    Good h = Σ[ a ∈ coHom 2 X ] (fst restrict a ≡ read h) × (¬ isInKer ev (power a))

    private
      either : (fst restrict t ≡ read basis) ⊎ (fst restrict t ≡ GroupStr.inv (snd V) (read basis)) →
        Good basis
      either (inl p) = t , p , survives
      either (inr p) = -ₕ t , (IsGroupHom.presinv (snd restrict) t
        ∙ cong (GroupStr.inv (snd V)) p ∙ GroupTheory.invInv V _) , λ z → survives (sign ev t z)

    abstract
      initial : Good basis
      initial = either Coord.sign

      raise : (n : ℕ) → ¬ n mod 7 ≡ 0 → (h : CP.HP 1 → L) → Good h →
        Good (λ z → P.power n (h z))
      raise n nz h (a , eq , live) = mul n a ,
        (homPresℤ· restrict a (pos n) ∙ cong (mul n) eq ∙ sym (power-read n h)) ,
        λ z → live (scale ev n a nz z)

      no-extension : (h : CP.HP 1 → L) → Good h → (g : X → L) →
        ((x : B) → g (incl7 x) ≡ h x) → ⊥
      no-extension h (a , eq , live) g q = live (cong (λ u → fst ev (power u))
        (injective _ _ (eq ∙ sym (cong read (funExt q)))) ∙ vanishes ev g)

open ProjectiveDetect public
