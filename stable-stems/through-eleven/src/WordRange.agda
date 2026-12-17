{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WordRange where

private
  module WordColumns where
    -- Positive columns of the graph are the ordinary suspension
    -- extension, restricted to the pointed summand in each word.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Equiv
    open import Cubical.Foundations.Isomorphism
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Homogeneous
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.GroupoidLaws using (rUnit)
    open import Cubical.Foundations.HLevels
    open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
    open import Cubical.HITs.Susp using (ΩSuspAdjointIso; Susp∙; north; south; merid)
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Algebra.AbGroup.Base using (AbGroup)
    open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
    open import Cubical.Homotopy.EilenbergMacLane.Properties using
      (Iso-EM-ΩEM+1; EM≃ΩEM+1; EM→ΩEM+1-0ₖ; isHomogeneousEM)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom≅coHomRed)
    import WordGraph
    import SuspensionRestriction as R

    private
      set-equiv : {A B : Type₀} → A ≃ B → ST.∥ A ∥₂ ≃ ST.∥ B ∥₂
      set-equiv e = isoToEquiv (ST.setTruncIso (equivToIso e))

      trivial : {A B : Type₀} (f : A → B) → isContr A → isContr B → isEquiv f
      trivial f a b = isoToIsEquiv (iso f (λ _ → fst a) (λ _ → isContr→isProp b _ _) (snd a))

    module On (X : Pointed₀) (low : isConnected 2 (typ X))
      (c : isConnected 3 (typ (Ω (Susp∙ (typ X))))) (A : AbGroup ℓ-zero) where
      module G = WordGraph.For X c
      module H = G.With A
      open G using (B; R)
      module E = R.On X (typ B) c

      module At (n : ℕ) where
        private
          Y = EM∙ A n
          Z = EM∙ A (suc n)
          e = Iso-EM-ΩEM+1 {G = A} n
          p : Y ≃∙ Ω Z
          p = EM≃ΩEM+1 n , EM→ΩEM+1-0ₖ n

        adj : (X →∙ Y) ≃ (R →∙ Z)
        adj = isoToEquiv (compIso (pre∘∙equiv p) ΩSuspAdjointIso)
        inp = equivΠCod (λ (_ : typ B) → adj)
        out : (B →∙ Y) ≃ (B →∙ Ω Z)
        out = isoToEquiv (pre∘∙equiv p)
        module D = H.Degree n
        col : ST.∥ (typ B → X →∙ Y) ∥₂ → ST.∥ (typ B → typ Y) ∥₂
        col = ST.map (λ g b → E.Extend.extend A n (fst (g b)) b)

        private
          read : (g : X →∙ Y) → fst (fst adj g) ≡ E.Extend.read A n (fst g)
          read g = funExt λ { north → refl ; south → refl ; (merid x i) → refl }

        abstract
          square : (g : typ B → X →∙ Y) →
            ST.∣ fst (invEq out (D.D.W.compare (fst inp g))) ∣₂ ≡ col ST.∣ g ∣₂
          square g = cong ST.∣_∣₂ (funExt λ b → cong (Iso.inv e)
            (sym (doubleCompPath-filler refl (cong (fst (fst adj (g b))) b) refl)
              ∙ cong (λ f → cong f b) (read (g b)) ∙ rUnit _
              ∙ cong (cong (E.Extend.read A n (fst (g b))) b ∙_)
                (sym (cong (Iso.fun e) (snd (g b)) ∙ snd p))))

      private
        bottom : (X : Pointed₀) → isConnected 2 (typ X) → isContr (X →∙ EM∙ A 0)
        bottom X h = const∙ _ _ , λ g → →∙Homogeneous≡ (isHomogeneousEM {G = A} 0)
          (funExt λ x → sym (snd g) ∙ cong (Tr.rec (hLevelEM A 0) (fst g))
            (isContr→isProp h Tr.∣ pt X ∣ₕ Tr.∣ x ∣ₕ))
        only : {P : Type₀} → isContr P → isContr ST.∥ P ∥₂
        only a = ST.∣ fst a ∣₂ , ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ST.∣_∣₂ (snd a g)

      abstract
        initial : H.C.All 1
        initial = H.initial , At.D.column 0 (trivial _
          (only (isContrΠ (λ b → isOfHLevelRetractFromIso 0 (invIso (equivToIso (At.adj 0))) (bottom X low))))
          (only (isOfHLevelRetractFromIso 0 (invIso (equivToIso (At.out 0))) (bottom B (isConnectedSubtr 2 1 c)))))

      step : (n : ℕ) → isEquiv (At.col (suc n)) → isEquiv (H.C.H (suc (suc n)))
      step n e = D.D.column (lCancelIsEquiv (fst out) _
        (rCancelIsEquiv _ (fst inp)
          (subst isEquiv (sym (funExt (ST.elim (λ _ → ST.isSetPathImplicit) D.square))) e) (snd inp)) (snd out))
        where
        module D = At (suc n)
        inp = set-equiv D.inp
        out = compEquiv (set-equiv (invEquiv D.out)) (invEquiv (fst (coHom≅coHomRed n A B)))

-- The first coordinate and all off-diagonal columns of the
-- evaluation map, uniformly for spheres of dimension at least two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; _·_; +-suc; +-assoc)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSusp)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom≅coHomRed)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (isSet-Sn→∙EM)
import LoopSphereClasses
import OddJames

private
  trivial : {A B : Type₀} (f : A → B) → isContr A → isContr B → isEquiv f
  trivial f a b = isoToIsEquiv (iso f (λ _ → fst a) (λ _ → isContr→isProp b _ _) (snd a))

module On (l : ℕ) (letters : isConnectedFun (4 + l) (toSusp (S₊∙ (2 + l)))) where
  d = 2 + l
  X = S₊∙ d
  U = typ (Ω (S₊∙ (suc d)))
  c : isConnected 3 U
  c = isConnectedSubtr' l 3 (isConnectedPath (suc d) (sphereConnected (suc d)) _ _)
  low : isConnected 2 (typ X)
  low = isConnectedSubtr' (suc l) 2 (sphereConnected d)
  module W = LoopSphereClasses.At l letters

  module At (A : AbGroup ℓ-zero) where
    module L = W.On A
    module R = WordColumns.On X low c A
    open R.At using (col)
    open R.H.C using (All; H)

    private
      module First where
        F = X →∙ EM∙ A d
        const : Iso F (U → F)
        Iso.fun const f _ = f
        Iso.inv const h = h refl
        Iso.sec const h = funExt λ w → cong (Tr.rec (isSet-Sn→∙EM A d) h)
          (isContr→isProp (isConnectedSubtr 2 1 c) Tr.∣ refl ∣ₕ Tr.∣ w ∣ₕ)
        Iso.ret const _ = refl

        input = isoToEquiv (ST.setTruncIso const)
        output = isoToEquiv (ST.setTruncIso
          (elim.isIsoPrecompose (toSusp X) (2 + d) (λ _ → EM A d , hLevelEM A d) letters))
        forget = invEquiv (fst (coHom≅coHomRed (suc l) A X))
        square : (fst output ∘ col d ∘ fst input) ≡ fst forget
        square = funExt (ST.elim (λ _ → ST.isSetPathImplicit) λ g →
          cong ST.∣_∣₂ (funExt (R.E.Extend.letter A d (fst g))))
        basis : isEquiv (col d)
        basis = lCancelIsEquiv (fst output) (col d)
          (rCancelIsEquiv (fst output ∘ col d) (fst input)
            (subst isEquiv (sym square) (snd forget)) (snd input)) (snd output)

      before : (n r : ℕ) → r + n ≡ l → isEquiv (col (suc n))
      before n r eq = trivial _ (input , ST.elim (λ _ → ST.isSetPathImplicit)
        λ g → cong ST.∣_∣₂ (funExt λ b → unique _ (g b))) (L.away 0 n r (aux ∙ cong (3 +_) eq))
        where
        aux : r + (3 + n) ≡ 3 + (r + n)
        aux = +-suc r (2 + n) ∙ cong suc (+-suc r (suc n) ∙ cong suc (+-suc r n))
        conn : isConnected (3 + n) (typ X)
        conn = isConnectedSubtr (3 + n) r
          (subst (λ j → isConnected j (typ X)) (sym (aux ∙ cong (3 +_) eq)) (sphereConnected d))
        unique : isProp (X →∙ EM∙ A (suc n))
        unique f g = →∙Homogeneous≡ (isHomogeneousEM {G = A} (suc n)) (funExt λ x →
          cong (Tr.rec (hLevelEM A (suc n)) (fst f)) (isContr→isProp conn Tr.∣ x ∣ₕ Tr.∣ pt X ∣ₕ)
          ∙ snd f ∙ sym (snd g)
          ∙ cong (Tr.rec (hLevelEM A (suc n)) (fst g)) (isContr→isProp conn Tr.∣ pt X ∣ₕ Tr.∣ x ∣ₕ))
        input : ST.∥ (U → X →∙ EM∙ A (suc n)) ∥₂
        input = ST.∣ (λ _ → const∙ _ _) ∣₂

      small : (n r : ℕ) → r + n ≡ l → All (2 + n)
      small zero r e = R.initial , R.step 0 (before 0 r e)
      small (suc n) r e = small n (suc r) (sym (+-suc r n) ∙ e) , R.step (suc n) (before (suc n) r e)

    abstract
      through : All (suc d)
      through = small l 0 refl , R.step (suc l) First.basis

      off : (n : ℕ) → isContr (L.H n) → isContr (L.H (d + n)) → isEquiv (H (suc (d + n)))
      off n a b = R.step (suc (l + n)) (trivial _
        (subst (λ Z → isContr ST.∥ (U → Z) ∥₂) (sym (OddJames.On.sphere A d n)) a) b)

      away : (j r m : ℕ) → m + (3 + r) ≡ suc d →
        isEquiv (H (suc (d + (j · d + suc r))))
      away j r m e = off (j · d + suc r) (L.away j r m e)
        (subst (λ n → isContr (L.H n)) (sym (+-assoc d (j · d) (suc r))) (L.away (suc j) r m e))

-- Extend a left-associated interval of verified columns.
infixl 3 _▻_
_▻_ : {A B : Type₀} → A → B → Σ A (λ _ → B)
a ▻ b = a , b
